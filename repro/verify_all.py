#!/usr/bin/env python3
"""verify_all.py: fail-closed verifier for the Erdős #644 (r = 7) 37/44 release kit (version 1.3.0).

Python 3 standard library only. Run from the kit root:

    python3 -IB repro/verify_all.py                      # static checks + recorded results
    python3 -IB repro/verify_all.py --lean /path/to/lean # also a live Lean 4.37.0 compile
    python3 -IB repro/verify_all.py --compare-replay out.json
                                                         # also compare a fresh C++20 replay output

What each label means (a label is printed only for checks that were actually run):

  STATIC_OK                 SHA-256 manifest of the kit, the pinned SHA-256 of the Lean file,
                            `import Init` as the only import, and a forbidden-token scan of the
                            whole file (comments included; only the `Lean.` namespace check is
                            applied to code with comments and strings removed) all pass.
  RECORDED_DUAL_ISA_OK      The two shipped records of official Lean 4.37.0 checks (x86_64 and
                            aarch64) refer to this exact file, report exit 0 with zero errors and
                            zero warnings, list every required theorem, and every listed theorem
                            depends only on propext, Classical.choice and Quot.sound.
                            These are RECORDS of earlier runs; nothing is re-run by this check.
  REPLAY_RECEIPTS_OK        The pinned SHA-256 of repro/replay/unified644_replay.cpp matches, and
                            the two shipped C++20 replay receipts (x86_64 and aarch64) refer to
                            this Lean file and this source, report PASS with identical -O3 and
                            sanitized outputs, have identical outputs on both architectures, and
                            report the exact expected counts (292 lemmas, 0 mismatches, 110 splits,
                            1,101 leaves, 331,776 combinations, 243 Farkas refutations, 0 failures,
                            all three replay controls passed).
  REPLAY_MATCH_OK           (only with --compare-replay) the given output file of a fresh replay run
                            equals the output stored in the shipped receipts.
  LIVE_LEAN_OK              (only with --lean) The given Lean binary reports version 4.37.0,
                            compiles the file with exit 0, no error or warning, no sorryAx, and
                            every `#print axioms` line names only standard axioms, including all
                            required theorems.

Overall verdict:
  PASS_STATIC_AND_RECORDED          static checks + recorded dual-ISA results; live Lean NOT run
  PASS_STATIC_RECORDED_AND_LIVE     the above plus a live Lean compile on this machine
  FAIL                              any check failed (exit 1)
  CONTROLS_FAILED                   a built-in negative control was not rejected (exit 2)

Built-in controls run before any other check, on nine in-memory mutants: a forbidden token, a second import, a
receipt with a non-standard axiom, a receipt hiding a failed check behind a PASS verdict,
a receipt missing a required theorem, a duplicated theorem line in a transcript, a
receipt of a different file, a use of the `Lean.` namespace in code, and a replay receipt
reporting one leaf-argument mismatch. Each must be rejected, or the verifier refuses to give a verdict.
"""
import copy
import hashlib
import json
import os
import re
import subprocess
import sys

LEAN_FILE = "repro/lean/Erdos_644_37_44.lean"
LEAN_SHA256 = "362d0a6d2fdfa63662cf53729576301cf2f8852f5c352f1cf65a80fbe0c51d7e"
RECORDS = {"x86_64": "repro/receipts/lean_check_x86_64.json",
           "aarch64": "repro/receipts/lean_check_aarch64.json"}
LEAN_BIN_SHA256 = {"x86_64": "d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490",
                   "aarch64": "0575085986a3f5e80231fe297f710449847b31248919325df4af334b8cd33735"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = ["erdos644_bound_37_44", "Hyper.Fourteen.finite", "FourTests.impossible",
            "Hyper.Fourteen.build", "Hyper.Fourteen.block", "Hyper.Arbitrary.transfer",
            "erdos644_bound_16_19", "Hyper.Switch13.finite", "Hyper.Nineteen.exactCap",
            "erdos644_bound_59_70", "erdos644_bound_27_32", "Hyper.Arbitrary.exception"]
EXPECTED_THEOREM_COUNT = 125
REPLAY_SRC = "repro/replay/unified644_replay.cpp"
REPLAY_SRC_SHA256 = "350cdbb0b2241dc6db367a902f86160c8b08abdd8c09903e889d6e108b2f035e"
REPLAY_RECEIPTS = {"x86_64": "repro/receipts/farkas_replay_x86_64.json",
                   "aarch64": "repro/receipts/farkas_replay_aarch64.json"}
REPLAY_EXPECTED = {"defined_kill_theorems": 292, "used_kill_theorems": 243,
                   "unused_kill_theorems": 49, "kill_params_checked": 4343,
                   "kill_param_algebraic_mismatches": 0, "rcases_nodes": 110,
                   "leaf_nodes": 1101, "leaf_arg_checks": 13244, "leaf_arg_mismatches": 0,
                   "covered_active_combinations": 331776,
                   "covered_total_with_unused_u9": 663552, "tree_clean_end": True,
                   "proved_pure_rational_farkas": 243, "proved_integer_branch_and_bound": 0,
                   "failed_kills": 0, "total_farkas_certs_verified": 243}
FORBIDDEN = [r"\bsorry\b", r"\badmit\b", r"native_decide", r"bv_decide", r"implemented_by",
             r"\bextern\b", r"\bunsafe\b", r"\bopaque\b", r"partial\s+def", r"\baxiom\b",
             r"\bmacro\b", r"\belab\b", r"\bsyntax\b", r"\bnotation\b", r"#eval", r"#exit",
             r"run_cmd", r"run_tac", r"\binitialize\b", r"ofReduceBool", r"trustCompiler",
             r"\bIO\b", r"open\s+Lean", r"\battribute\b", r"debug\.", r"@\[csimp"]
# Checked on code only (comments and string literals removed), because the file's
# prose comments use the word "Lean" at the end of a sentence ("... called by Lean.").
FORBIDDEN_CODE_ONLY = [r"\bLean\."]


def strip_comments(text):
    """Replace Lean comments (nested /- -/ blocks, -- lines) and string literals by spaces,
    keeping newlines so that line numbers are preserved."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1; out.append("  "); i += 2; continue
            if two == "-/":
                depth -= 1; out.append("  "); i += 2; continue
            out.append("\n" if text[i] == "\n" else " "); i += 1; continue
        if two == "/-":
            depth = 1; out.append("  "); i += 2; continue
        if two == "--":
            while i < n and text[i] != "\n":
                out.append(" "); i += 1
            continue
        if text[i] == '"':
            out.append(" "); i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append("  "); i += 2; continue
                out.append("\n" if text[i] == "\n" else " "); i += 1
            out.append(" "); i += 1; continue
        out.append(text[i]); i += 1
    return "".join(out)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def scan_source(text):
    """Return a list of problems found in the Lean source text."""
    bad = []
    for pat in FORBIDDEN:
        for m in re.finditer(pat, text):
            line = text.count("\n", 0, m.start()) + 1
            bad.append(f"forbidden token {pat!r} at line {line}")
    code = strip_comments(text)
    for pat in FORBIDDEN_CODE_ONLY:
        for m in re.finditer(pat, code):
            line = code.count("\n", 0, m.start()) + 1
            bad.append(f"forbidden token {pat!r} in code at line {line}")
    imports = [l.strip() for l in text.splitlines() if l.startswith("import ")]
    if imports != ["import Init"]:
        bad.append(f"imports are {imports}, expected exactly ['import Init']")
    return bad


def check_record(rec, isa):
    """Return a list of problems in one recorded Lean check."""
    bad = []
    if rec.get("isa") != isa:
        bad.append(f"{isa}: receipt isa is {rec.get('isa')!r}")
    if "version 4.37.0" not in str(rec.get("lean_version", "")):
        bad.append(f"{isa}: Lean version is not 4.37.0")
    if rec.get("lean_bin_sha256") != LEAN_BIN_SHA256.get(isa):
        bad.append(f"{isa}: Lean binary sha256 does not match the official {isa} 4.37.0 release")
    if rec.get("file_sha256") != LEAN_SHA256:
        bad.append(f"{isa}: receipt refers to a different file")
    if rec.get("verdict") != "PASS" or rec.get("exit_code") != 0:
        bad.append(f"{isa}: recorded verdict/exit is {rec.get('verdict')}/{rec.get('exit_code')}")
    if rec.get("errors_count") != 0 or rec.get("warnings_count") != 0:
        bad.append(f"{isa}: recorded errors/warnings {rec.get('errors_count')}/{rec.get('warnings_count')}")
    th = rec.get("theorems")
    if not isinstance(th, dict) or not th:
        return bad + [f"{isa}: no theorem list"]
    if len(th) != EXPECTED_THEOREM_COUNT:
        bad.append(f"{isa}: {len(th)} theorems recorded, expected {EXPECTED_THEOREM_COUNT}")
    for name in REQUIRED:
        if name not in th:
            bad.append(f"{isa}: required theorem {name} missing")
    for name, axs in th.items():
        if not isinstance(axs, list) or not set(axs) <= STANDARD:
            bad.append(f"{isa}: {name} depends on {axs}")
    return bad


def check_replay_receipt(rec, isa):
    """Return a list of problems in one C++20 replay receipt."""
    bad = []
    if rec.get("isa") != isa:
        bad.append(f"replay {isa}: receipt isa is {rec.get('isa')!r}")
    if rec.get("lean_file_sha256") != LEAN_SHA256:
        bad.append(f"replay {isa}: receipt refers to a different Lean file")
    if rec.get("replay_source_sha256_shipped") != REPLAY_SRC_SHA256:
        bad.append(f"replay {isa}: receipt refers to a different replay source")
    if rec.get("verdict") != "PASS" or rec.get("o3_and_sanitized_outputs_identical") is not True:
        bad.append(f"replay {isa}: verdict/parity is {rec.get('verdict')}/"
                   f"{rec.get('o3_and_sanitized_outputs_identical')}")
    out = rec.get("output")
    if not isinstance(out, dict) or out.get("all_pass") is not True:
        return bad + [f"replay {isa}: output missing or all_pass is not true"]
    ft = out.get("fourtests_replay", {})
    for key, want in REPLAY_EXPECTED.items():
        if ft.get(key) != want:
            bad.append(f"replay {isa}: {key} is {ft.get(key)!r}, expected {want!r}")
    controls = out.get("controls", {})
    if len(controls) != 3 or not all(v is True for v in controls.values()):
        bad.append(f"replay {isa}: controls {controls}")
    if out.get("arithmetic_bounds", {}).get("all_ok") is not True:
        bad.append(f"replay {isa}: arithmetic checks did not all pass")
    return bad


def parse_axiom_lines(text):
    """Parse `'name' depends on axioms: [a, b]` lines. Duplicates are reported."""
    out, dups = {}, []
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        name = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        if name in out:
            dups.append(name)
        out[name] = axs
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        if m.group(1) in out:
            dups.append(m.group(1))
        out[m.group(1)] = []
    return out, dups


def check_transcript(text, isa):
    bad = []
    th, dups = parse_axiom_lines(text)
    if dups:
        bad.append(f"{isa} transcript: duplicated theorem lines {sorted(set(dups))}")
    if len(th) != EXPECTED_THEOREM_COUNT:
        bad.append(f"{isa} transcript: {len(th)} theorems, expected {EXPECTED_THEOREM_COUNT}")
    for name in REQUIRED:
        if name not in th:
            bad.append(f"{isa} transcript: {name} missing")
    for name, axs in th.items():
        if not set(axs) <= STANDARD:
            bad.append(f"{isa} transcript: {name} depends on {axs}")
    return bad


def run_controls(text, records, replays):
    """Each in-memory mutant must be rejected. Returns a list of controls that were NOT rejected."""
    failures = []
    if not scan_source(text + "\ntheorem t : False := by sorry\n"):
        failures.append("forbidden-token mutant accepted")
    if not scan_source("import Init\nimport Lean\n" + text):
        failures.append("extra-import mutant accepted")
    if not scan_source(text + "\ndef leak : Nat := Lean.versionString.length\n"):
        failures.append("code-level Lean. mutant accepted")
    base = records["x86_64"]
    r = copy.deepcopy(base); r["theorems"]["erdos644_bound_37_44"] = ["propext", "sorryAx"]
    if not check_record(r, "x86_64"):
        failures.append("non-standard-axiom receipt accepted")
    r = copy.deepcopy(base); r["warnings_count"] = 1
    if not check_record(r, "x86_64"):
        failures.append("receipt hiding a warning behind PASS accepted")
    r = copy.deepcopy(base); del r["theorems"]["FourTests.impossible"]
    if not check_record(r, "x86_64"):
        failures.append("receipt missing a required theorem accepted")
    r = copy.deepcopy(base); r["file_sha256"] = "0" * 64
    if not check_record(r, "x86_64"):
        failures.append("receipt of a different file accepted")
    line = "'erdos644_bound_37_44' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    good = "".join(f"'{n}' depends on axioms: [propext]\n" for n in base["theorems"])
    if not check_transcript(good + line, "control"):
        failures.append("transcript with a duplicated theorem line accepted")
    r = copy.deepcopy(replays["x86_64"]); r["output"]["fourtests_replay"]["leaf_arg_mismatches"] = 1
    if not check_replay_receipt(r, "x86_64"):
        failures.append("replay receipt with a leaf-argument mismatch accepted")
    return failures


def live_lean(lean, path):
    bad = []
    try:
        v = subprocess.run([lean, "--version"], capture_output=True, text=True, timeout=60)
    except Exception as e:
        return [f"cannot run {lean}: {e}"], ""
    if "version 4.37.0" not in v.stdout:
        bad.append(f"Lean binary is not 4.37.0: {v.stdout.strip()}")
        return bad, ""
    try:
        p = subprocess.run([lean, "-j", "1", os.path.basename(path)], cwd=os.path.dirname(path),
                           capture_output=True, text=True, timeout=3600)
    except subprocess.TimeoutExpired:
        return ["live Lean compile timed out after 3600 s"], ""
    out = p.stdout + p.stderr
    if p.returncode != 0:
        bad.append(f"live Lean exit code {p.returncode}")
    if re.search(r"\berror\b", out):
        bad.append("live Lean output contains an error")
    if re.search(r"\bwarning\b", out):
        bad.append("live Lean output contains a warning")
    if "sorryAx" in out:
        bad.append("live Lean output mentions sorryAx")
    bad += check_transcript(out, "live")
    return bad, out


def main():
    args = sys.argv[1:]
    usage = "usage: python3 -IB repro/verify_all.py [--lean /path/to/lean] [--compare-replay out.json]"
    opts = {}
    for flag in ("--lean", "--compare-replay"):
        if flag in args:
            i = args.index(flag)
            if i + 1 >= len(args):
                print(usage)
                return 2
            opts[flag] = args[i + 1]
    lean = opts.get("--lean")
    fresh_replay = opts.get("--compare-replay")
    root = os.getcwd()
    if not os.path.exists(os.path.join(root, LEAN_FILE)):
        print("FAIL: run from the kit root (repro/lean/Erdos_644_37_44.lean not found)")
        return 1

    text = open(os.path.join(root, LEAN_FILE), encoding="utf-8").read()
    records = {isa: json.load(open(os.path.join(root, p), encoding="utf-8")) for isa, p in RECORDS.items()}
    replays = {isa: json.load(open(os.path.join(root, p), encoding="utf-8"))
               for isa, p in REPLAY_RECEIPTS.items()}

    failed_controls = run_controls(text, records, replays)
    if failed_controls:
        print("CONTROLS_FAILED:", "; ".join(failed_controls))
        return 2
    print("controls: 9/9 negative controls rejected as required")

    problems = []
    # Kit manifest.
    sums = os.path.join(root, "SHA256SUMS")
    if not os.path.exists(sums):
        problems.append("SHA256SUMS missing")
    else:
        listed = 0
        for line in open(sums, encoding="utf-8"):
            line = line.strip()
            if not line:
                continue
            digest, name = line.split(None, 1)
            name = name.lstrip("*")
            listed += 1
            if not os.path.exists(os.path.join(root, name)):
                problems.append(f"manifest file missing: {name}")
            elif sha256_file(os.path.join(root, name)) != digest:
                problems.append(f"sha256 mismatch: {name}")
        print(f"manifest: {listed} entries checked")
    if sha256_file(os.path.join(root, LEAN_FILE)) != LEAN_SHA256:
        problems.append("Lean file sha256 differs from the pinned value")
    problems += scan_source(text)
    if problems:
        print("FAIL:", "; ".join(problems))
        return 1
    print("STATIC_OK")

    for isa in RECORDS:
        problems += check_record(records[isa], isa)
        tpath = os.path.join(root, f"transcripts/lean-axioms-{isa}.txt")
        if os.path.exists(tpath):
            problems += check_transcript(open(tpath, encoding="utf-8").read(), isa)
        else:
            problems.append(f"transcript missing for {isa}")
    if problems:
        print("FAIL:", "; ".join(problems))
        return 1
    print("RECORDED_DUAL_ISA_OK (records of earlier official runs; not re-run here)")

    if sha256_file(os.path.join(root, REPLAY_SRC)) != REPLAY_SRC_SHA256:
        problems.append("replay source sha256 differs from the pinned value")
    for isa in REPLAY_RECEIPTS:
        problems += check_replay_receipt(replays[isa], isa)
    if replays["x86_64"].get("output") != replays["aarch64"].get("output"):
        problems.append("replay outputs differ between x86_64 and aarch64")
    if problems:
        print("FAIL:", "; ".join(problems))
        return 1
    print("REPLAY_RECEIPTS_OK (shipped C++20 replay receipts; not re-run here)")

    if fresh_replay is not None:
        try:
            fresh = json.load(open(fresh_replay, encoding="utf-8"))
        except Exception as e:
            print(f"FAIL: cannot read replay output {fresh_replay}: {e}")
            return 1
        if fresh != replays["x86_64"]["output"]:
            print("FAIL: fresh replay output differs from the shipped receipts")
            return 1
        print("REPLAY_MATCH_OK (fresh replay output equals the shipped receipts)")

    if lean is None:
        print("live Lean: NOT RUN (pass --lean /path/to/lean-4.37.0/bin/lean to run it)")
        print("VERDICT: PASS_STATIC_AND_RECORDED")
        return 0
    live_bad, _ = live_lean(lean, os.path.join(root, LEAN_FILE))
    if live_bad:
        print("FAIL:", "; ".join(live_bad))
        return 1
    print("LIVE_LEAN_OK")
    print("VERDICT: PASS_STATIC_RECORDED_AND_LIVE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
