/- Erdős #644 · Round 14 · Keven Crick · 18 December 2026
   Main result: erdos644_bound_37_44, for every k ≥ 2.
   Pure Init. This file includes the complete Round 13 dependency and
   auxiliary finite projection lemmas. No solver is called by Lean.
   The source below the Round 13 heading starts with the original file.
-/

/- Erdős #644 · Round 13 · Keven Crick · kevencrick@icloud.com
   Standalone Lean 4.37.0 proof. See erdos644_bound_16_19 at the end.
   The only import is Init. Ancillary graph and trace results precede the final proof. -/
import Init

-- ===== reference/Erdos_644_59_70.lean =====
/- Erdős #644, Part I. The unrestricted upper bound ceil((59k+2(k mod 2))/70).
   Keven Crick · kevencrick@icloud.com · 18 December 2026
   [verified] Lean 4.37.0, Init only. Run lean Erdos_644_59_70.lean
   Review the expanded final statement erdos644_bound_59_70 at the end.
   The bound leaves the 3/4 conjecture open.
   Provenance: the strategy of minimizing a triple and four early mask supports
   come from skyvegetable666, github.com/skyvegetable666/erdos-644-11-over-13
   (revision 671f726). See Proof.md for the distinction and the proof guide.
-/

-- ===== Core7.lean =====
-- Pure Init. Lists represent finite sets. Repeated edges in local tests are harmless.
set_option maxHeartbeats 2000000
namespace Hyper
variable {α : Type}

def Uniform (H : List (List α)) (k : Nat) :=
  ∀ E ∈ H, E.Nodup ∧ E.length = k
def Local (H : List (List α)) (r : Nat) :=
  ∀ F : List (List α), (∀ E ∈ F, E ∈ H) → F ≠ [] → F.length ≤ r →
  ∃ u v : α, ∀ E ∈ F, u ∈ E ∨ v ∈ E
def Bound (H : List (List α)) (m : Nat) :=
  ∃ X : List α, X.length ≤ m ∧ ∀ E ∈ H, ∃ u ∈ X, u ∈ E
def Miss (X E : List α) := ∀ u ∈ X, u ∉ E
def Avoid (H : List (List α)) (m : Nat) :=
  ∀ X : List α, X.length ≤ m → ∃ E ∈ H, Miss X E

theorem avoid_of_not {H : List (List α)} {m} (h : ¬ Bound H m) : Avoid H m := by
  intro X hX
  apply Classical.byContradiction
  intro hn
  apply h
  refine ⟨X, hX, ?_⟩
  intro E hE
  apply Classical.byContradiction
  intro bad
  exact hn ⟨E,hE,fun u hu he => bad ⟨u,hu,he⟩⟩

variable [DecidableEq α]
def cap (A B : List α) := A.filter (fun v => decide (v ∈ B))
def diff (A B : List α) := A.filter (fun v => decide (v ∉ B))
@[simp] theorem inc {A B : List α} {u : α} : u ∈ cap A B ↔ u ∈ A ∧ u ∈ B := by simp [cap]
@[simp] theorem indf {A B : List α} {u : α} : u ∈ diff A B ↔ u ∈ A ∧ u ∉ B := by simp [diff]
theorem sizes (A B : List α) : (cap A B).length + (diff A B).length = A.length := by
  unfold cap diff
  induction A with
  | nil => rfl
  | cons u A ih =>
    by_cases h : u ∈ B <;> simp only [List.filter_cons, decide_eq_true_eq, h, ite_true,
      ite_false, not_true_eq_false, not_false_eq_true,List.length_cons] <;> omega

theorem inclen {A B : List α} (hA : A.Nodup) (hB : B.Nodup) :
    (cap A B).length = (cap B A).length := by
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset (show (cap A B).Nodup from List.filter_sublist.nodup hA)
    intro v hv
    exact inc.mpr (inc.mp hv).symm
  · apply List.Nodup.length_le_of_subset (show (cap B A).Nodup from List.filter_sublist.nodup hB)
    intro v hv
    exact inc.mpr (inc.mp hv).symm

theorem boundTrace {A B : List α} {t : Nat} (ha : A.Nodup) (ht : t ≤ A.length)
    (hm : Miss (A.take t) B) : (cap A B).length + t ≤ A.length := by
  have hh : A.take t ⊆ diff A B := fun v hv => indf.mpr ⟨List.take_subset t A hv,hm v hv⟩
  have hs := (List.take_sublist t A).nodup ha |>.length_le_of_subset hh
  rw [List.length_take] at hs
  have := sizes A B
  omega

theorem eraseFirst {A B C : List α} (hn : Miss (cap A B) C) :
    cap (diff A B) C = cap A C := by
  unfold cap diff
  rw [List.filter_filter]
  apply List.filter_congr
  intro u hu
  by_cases h : u ∈ C
  · have b : u ∉ B := fun hb => hn u (inc.mpr ⟨hu,hb⟩) h
    simp [b,h]
  · simp [h]
theorem swap {A B C : List α} (hn : Miss (cap A B) C) : Miss (cap B A) C :=
  fun u hu => hn u (inc.mpr (inc.mp hu).symm)
theorem turn {A B C : List α} (hn : Miss (cap A B) C) : Miss (cap C A) B :=
  fun u hu hb => hn u (inc.mpr ⟨(inc.mp hu).2,hb⟩) (inc.mp hu).1

theorem minNat {P : Nat → Prop} (a : Nat) (ha : P a) : ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∃ b, b < a ∧ P b
    · obtain ⟨b,hb,hp⟩ := h
      exact ih b hb hp
    · exact ⟨a,ha,fun y hy => Nat.le_of_not_lt (fun hl => h ⟨y,hl,hy⟩)⟩
end Hyper

-- ===== Foundation.lean =====
set_option maxHeartbeats 3000000
namespace Hyper
variable {α : Type} [DecidableEq α]
-- The hypotheses quantify only over nonempty subfamilies without duplicate edges.
def LocalSets (H : List (List α)) (r : Nat) :=
  ∀ F : List (List α), F.Nodup → (∀ E ∈ F, E ∈ H) → F ≠ [] → F.length ≤ r →
  ∃ u v : α, ∀ E ∈ F, u ∈ E ∨ v ∈ E
def TauLE (H : List (List α)) (m : Nat) :=
  ∃ X : List α, X.Nodup ∧ X.length ≤ m ∧ ∀ E ∈ H, ∃ u ∈ X, u ∈ E

theorem thin (X : List α) :
  ∃ Y : List α, Y.Nodup ∧ Y.length ≤ X.length ∧ (∀ v, v ∈ Y ↔ v ∈ X) := by
  induction X with
  | nil => exact ⟨[], by simp⟩
  | cons v X ih =>
    obtain ⟨Y,hy,hl,hm⟩ := ih
    by_cases h : v ∈ Y
    · refine ⟨Y,hy,by rw [List.length_cons]; omega,?_⟩
      intro u
      rw [List.mem_cons,← hm u]
      exact ⟨.inr,fun huv => huv.elim (fun e => e.symm ▸ h) id⟩
    · refine ⟨v::Y,List.nodup_cons.mpr ⟨h,hy⟩,by simp [hl],?_⟩
      intro u
      simp only [List.mem_cons, hm]
theorem liftLocal {H : List (List α)} {r} (loc : LocalSets H r) : Local H r := by
  intro F sub ne hl
  obtain ⟨G,hg,gl,eq⟩ := thin F
  have nz : G ≠ [] := by
    intro emp
    cases F with
    | nil => exact ne rfl
    | cons E F =>
      have mem := (eq E).mpr List.mem_cons_self
      simp [emp] at mem
  obtain ⟨u,v,hit⟩ := loc G hg (fun E h => sub E ((eq E).mp h)) nz (by omega)
  exact ⟨u,v,fun E he => hit E ((eq E).mpr he)⟩
theorem liftBound {H : List (List α)} {m} (b : Bound H m) : TauLE H m := by
  obtain ⟨X,hx,hh⟩ := b
  obtain ⟨Y,hy,hl,hm⟩ := thin X
  refine ⟨Y,hy,by omega,?_⟩
  intro E he
  obtain ⟨v,hv,g⟩ := hh E he
  exact ⟨v,(hm v).mpr hv,g⟩
end Hyper

-- ===== Packing.lean =====
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Hyper.Pack7
variable {α : Type}

def In3 (X Y Z : List α) (a : α) := a ∈ X ∨ a ∈ Y ∨ a ∈ Z

def Join (X Y Z : List α) (a b : α) :=
     (a ∈ X ∧ b ∈ X) ∨ (a ∈ Y ∧ b ∈ Y) ∨ (a ∈ Z ∧ b ∈ Z)

theorem Join.flip {X Y Z : List α} {a b : α} (h : Join X Y Z a b) : Join X Y Z b a := by
  unfold Join at *
  grind

theorem fill {s : Nat} (X Y Z W : List α)
   (hx : X.length ≤ s) (hy : Y.length ≤ s) (hz : Z.length ≤ s)
   (cap : X.length + Y.length + Z.length + W.length ≤ 3*s) :
   ∃ U V L : List α, U.length ≤ s ∧ V.length ≤ s ∧ L.length ≤ s ∧
      X ⊆ U ∧ Y ⊆ V ∧ Z ⊆ L ∧ ∀ u ∈ W, In3 U V L u := by
  let I := W.drop (s-X.length)
  have hi : I.length = W.length - (s-X.length) := List.length_drop
  refine ⟨X ++ W.take (s-X.length),Y ++ I.take (s-Y.length),Z ++ I.drop (s-Y.length),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [List.length_append,List.length_take]; omega
  · rw [List.length_append,List.length_take]; omega
  · rw [List.length_append,List.length_drop]; omega
  · exact List.subset_append_left _ _
  · exact List.subset_append_left _ _
  · exact List.subset_append_left _ _
  · intro u hu
    rw [← List.take_append_drop (s-X.length) W] at hu
    rcases List.mem_append.mp hu with hu|hu
    · exact .inl (List.mem_append.mpr (.inr hu))
    · change u ∈ I at hu
      rw [← List.take_append_drop (s-Y.length) I] at hu
      rcases List.mem_append.mp hu with hu|hu
      · exact .inr (.inl (List.mem_append.mpr (.inr hu)))
      · exact .inr (.inr (List.mem_append.mpr (.inr hu)))

def Bi (X Y Z P A : List α) := ∀ u ∈ P, ∀ v ∈ A, Join X Y Z u v

def Solution (s : Nat) (P A Q B R D W : List α) :=
  ∃ X Y Z : List α, X.length ≤ s ∧ Y.length ≤ s ∧ Z.length ≤ s ∧
    (∀ u ∈ A ++ B ++ D ++ W, In3 X Y Z u) ∧
    Bi X Y Z P A ∧ Bi X Y Z Q B ∧ Bi X Y Z R D ∧ (∀ u ∈ P++Q++R, In3 X Y Z u)

theorem overload {s : Nat} (P A Q B R D W : List α)
    (over : s < P.length+A.length)
    (s1 : P.length ≤ s)
    (s2 : P.length+A.length + Q.length+B.length ≤ 2*s)
    (s3 : P.length+A.length + R.length+D.length ≤ 2*s)
    (s4 : 3*P.length+2*A.length+Q.length+B.length+R.length+D.length+W.length ≤ 4*s) :
    Solution s P A Q B R D W := by
  let n := 2*s - (P.length+A.length+Q.length+B.length)
  let i := s-P.length
  let X := P ++ A.take i
  let Y := Q ++ B ++ P.take n ++ A.drop i
  let Z := R ++ D ++ P.drop n ++ A.drop i
  have hx : X.length = s := by
    simp only [X,i,List.length_append,List.length_take]; omega
  have hy : Y.length = Q.length + B.length + min n P.length + (A.length-i) := by
    simp only [Y,List.length_append,List.length_take,List.length_drop]
  have hz : Z.length = R.length+D.length+(P.length-n)+(A.length-i) := by
    simp only [Z,List.length_append,List.length_drop]
  obtain ⟨U,V,L,u,v,l,x,y,z,w⟩ := fill (s:=s) X Y Z W (by omega)
    (by unfold i n at *;omega) (by unfold i n at *;omega) (by unfold i n at *;omega)
  refine ⟨U,V,L,u,v,l,?_,?_,?_,?_,?_⟩
  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ((ha|ha)|ha)|ha
    · rw [← List.take_append_drop i A] at ha
      rcases List.mem_append.mp ha with ha|ha
      · exact .inl (x (by simp [X,ha]))
      · exact .inr (.inl (y (by simp [Y,ha])))
    · exact .inr (.inl (y (by simp [Y,ha])))
    · exact .inr (.inr (z (by simp [Z,ha])))
    · exact w a ha
  · intro a ha b hb
    rw [← List.take_append_drop i A] at hb
    rcases List.mem_append.mp hb with hb|hb
    · exact .inl ⟨x (by simp [X,ha]),x (by simp [X,hb])⟩
    · rw [← List.take_append_drop n P] at ha
      rcases List.mem_append.mp ha with ha|ha
      · exact .inr (.inl ⟨y (by simp [Y,ha]),y (by simp [Y,hb])⟩)
      · exact .inr (.inr ⟨z (by simp [Z,ha]),z (by simp [Z,hb])⟩)
  · exact fun _ ha _ hb => .inr (.inl ⟨y (by simp [Y,ha]),y (by simp [Y,hb])⟩)
  · exact fun _ ha _ hb => .inr (.inr ⟨z (by simp [Z,ha]),z (by simp [Z,hb])⟩)

  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha|ha)|ha
    · exact .inl (x (by simp [X,ha]))
    · exact .inr (.inl (y (by simp [Y,ha])))
    · exact .inr (.inr (z (by simp [Z,ha])))

theorem plain {s : Nat} (P A Q B R D W : List α)
    (s1 : P.length + A.length ≤ s)
    (s2 : Q.length + B.length ≤ s)
    (s3 : R.length + D.length ≤ s)
    (s7 : P.length+A.length+Q.length+B.length+R.length+D.length+W.length ≤ 3*s) :
    Solution s P A Q B R D W := by
  obtain ⟨X,Y,Z,x,y,z,u,v,t,w⟩ := fill (s:=s) (P++A) (Q++B) (R++D) W
    (by rw [List.length_append];omega) (by rw [List.length_append];omega)
    (by rw [List.length_append];omega) (by simp only [List.length_append];omega)
  refine ⟨X,Y,Z,x,y,z,?_,?_,?_,?_,?_⟩
  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ((ha|ha)|ha)|ha
    · exact .inl (u (by simp [ha]))
    · exact .inr (.inl (v (by simp [ha])))
    · exact .inr (.inr (t (by simp [ha])))
    · exact w a ha
  · exact fun _ ha _ hb => .inl ⟨u (by simp [ha]),u (by simp [hb])⟩
  · exact fun _ ha _ hb => .inr (.inl ⟨v (by simp [ha]),v (by simp [hb])⟩)
  · exact fun _ ha _ hb => .inr (.inr ⟨t (by simp [ha]),t (by simp [hb])⟩)
  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha|ha)|ha
    · exact .inl (u (by simp [ha]))
    · exact .inr (.inl (v (by simp [ha])))
    · exact .inr (.inr (t (by simp [ha])))

theorem packSmall {s : Nat} (P A Q B R D W : List α)
    (s0 : P.length+Q.length+R.length ≤ s)
    (s1 : P.length+A.length+Q.length+B.length ≤ 2*s)
    (s2 : P.length+A.length+R.length+D.length ≤ 2*s)
    (s3 : Q.length+B.length+R.length+D.length ≤ 2*s)
    (s4 : 3*P.length+2*A.length+Q.length+B.length+R.length+D.length+W.length ≤ 4*s)
    (s5 : P.length+A.length+3*Q.length+2*B.length+R.length+D.length+W.length ≤ 4*s)
    (s6 : P.length+A.length+Q.length+B.length+3*R.length+2*D.length+W.length ≤ 4*s)
    (s7 : P.length+A.length+Q.length+B.length+R.length+D.length+W.length ≤ 3*s) :
    Solution s P A Q B R D W := by
  by_cases p : s < P.length+A.length
  · exact overload P A Q B R D W p (by omega) s1 s2 s4
  by_cases q : s < Q.length+B.length
  · obtain ⟨X,Y,Z,x,y,z,m,b,a,d,g⟩ := overload Q B P A R D W q (by omega) (by omega) s3 (by omega)
    refine ⟨X,Y,Z,x,y,z,fun u hu => m u ?_,a,b,d,fun u hu => g u ?_⟩ <;> simp only [List.mem_append] at * <;> grind
  by_cases r : s < R.length+D.length
  · obtain ⟨X,Y,Z,x,y,z,m,d,a,b,g⟩ := overload R D P A Q B W r (by omega) (by omega) (by omega) (by omega)
    refine ⟨X,Y,Z,x,y,z,fun u hu => m u ?_,a,b,d,fun u hu => g u ?_⟩ <;> simp only [List.mem_append] at * <;> grind
  exact plain P A Q B R D W (by omega) (by omega) (by omega) s7
#print axioms packSmall
end Hyper.Pack7

-- ===== Classes.lean =====
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
def one (X Y Z : List α) := diff (diff X Y) Z
def two (X Y Z : List α) := diff (cap X Y) Z
def three (X Y Z : List α) := cap (cap X Y) Z
@[simp] theorem lone {X Y Z : List α} {u : α} :
    u ∈ one X Y Z ↔ u ∈ X ∧ u ∉ Y ∧ u ∉ Z := by simp [one, and_assoc]
@[simp] theorem ltwo {X Y Z : List α} {u : α} :
    u ∈ two X Y Z ↔ u ∈ X ∧ u ∈ Y ∧ u ∉ Z := by simp [two,and_assoc]
@[simp] theorem lthree {X Y Z : List α} {u : α} :
    u ∈ three X Y Z ↔ u ∈ X ∧ u ∈ Y ∧ u ∈ Z := by simp [three,and_assoc]

omit [DecidableEq α] in
theorem cardtrans {A B : List α} (ha : A.Nodup) (hb : B.Nodup)
    (h : ∀ u, u ∈ A ↔ u ∈ B) : A.length = B.length :=
  Nat.le_antisymm (ha.length_le_of_subset (fun a t => (h a).mp t))
    (hb.length_le_of_subset (fun a t => (h a).mpr t))

theorem one_size (X Y Z : List α) (d : X.Nodup) :
    (one X Y Z).length + (two X Y Z).length + (two X Z Y).length +
      (three X Y Z).length = X.length := by
  have a := sizes X Y
  have b := sizes (cap X Y) Z
  have c := sizes (diff X Y) Z
  have g : (cap (diff X Y) Z).length = (two X Z Y).length := by
    apply cardtrans
    · exact List.filter_sublist.nodup (List.filter_sublist.nodup d)
    · exact List.filter_sublist.nodup (List.filter_sublist.nodup d)
    · intro u
      simp only [inc,indf,ltwo]
      grind
  unfold one two three at *
  omega

theorem two_nd {X Y : List α} (Z : List α) (h : X.Nodup) :
   (two X Y Z).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup h)
theorem three_nd {X Y : List α} (Z : List α) (h : X.Nodup) :
   (three X Y Z).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup h)
theorem one_nd {X Y : List α} (Z : List α) (h : X.Nodup) :
   (one X Y Z).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup h)

theorem trilen (U V W : List α) (du : U.Nodup) (dv : V.Nodup) (dw : W.Nodup) :
    (cap V W).length = (three U V W).length + (two V W U).length ∧
    (cap U W).length = (three U V W).length + (two U W V).length ∧
    (cap U V).length = (three U V W).length + (two U V W).length ∧
    (one U V W).length + (two U V W).length + (two U W V).length +
      (three U V W).length = U.length ∧
    (one V U W).length + (two U V W).length + (two V W U).length +
      (three U V W).length = V.length ∧
    (one W U V).length + (two U W V).length + (two V W U).length +
      (three U V W).length = W.length := by
  have T1 : (three V W U).length = (three U V W).length :=
    cardtrans (three_nd _ dv) (three_nd _ du) (by intro u; simp only [lthree];grind)
  have T2 : (three U W V).length = (three U V W).length :=
    cardtrans (three_nd _ du) (three_nd _ du) (by intro u; simp only [lthree];grind)
  have T3 : (three V U W).length = (three U V W).length :=
    cardtrans (three_nd _ dv) (three_nd _ du) (by intro u; simp only [lthree];grind)
  have T4 : (three W U V).length = (three U V W).length :=
    cardtrans (three_nd _ dw) (three_nd _ du) (by intro u; simp only [lthree];grind)
  have T5 : (two V U W).length = (two U V W).length :=
    cardtrans (two_nd _ dv) (two_nd _ du) (by intro u; simp only [ltwo];grind)
  have T6 : (two W U V).length = (two U W V).length :=
    cardtrans (two_nd _ dw) (two_nd _ du) (by intro u; simp only [ltwo];grind)
  have T7 : (two W V U).length = (two V W U).length :=
    cardtrans (two_nd _ dw) (two_nd _ dv) (by intro u; simp only [ltwo];grind)
  have s : ∀ X Y Z : List α, (three X Y Z).length+(two X Y Z).length=(cap X Y).length :=
    fun X Y Z => sizes (cap X Y) Z
  have s1 := s V W U
  have s2 := s U W V
  have s3 := s U V W
  have h1 := one_size U V W du
  have h2 := one_size V U W dv
  have h3 := one_size W U V dw
  omega

theorem traces (E U V W : List α) (de : E.Nodup) (du : U.Nodup)
   (dv : V.Nodup) (dw : W.Nodup)
   (o : Miss (three U V W) E) (q : Miss (two U W V) E)
   (r : Miss (two U V W) E) :
   ∃ F : List α,
     (cap (two V W U) E).length + (cap (one U V W) E).length +
     (cap (one V U W) E).length + (cap (one W U V) E).length +
     F.length = E.length ∧
     ∀ u ∈ E, u ∈ cap (two V W U) E ∨ u ∈ cap (one U V W) E ∨
       u ∈ cap (one V U W) E ∨ u ∈ cap (one W U V) E ∨ u ∈ F := by
  let G := diff E U
  let I := diff G V
  let B := cap G V
  let F := diff I W
  have a : (cap (one U V W) E).length = (cap E U).length := by
    apply cardtrans (A:=cap (one U V W) E) (B:=cap E U) (List.filter_sublist.nodup (one_nd W du)) (List.filter_sublist.nodup de)
    intro u
    have oo : u ∈ three U V W → u ∉ E := o u
    have qq : u ∈ two U W V → u ∉ E := q u
    have rr : u ∈ two U V W → u ∉ E := r u
    simp only [inc,lone,ltwo,lthree] at *
    grind
  have g : G.Nodup := List.filter_sublist.nodup de
  have i : I.Nodup := List.filter_sublist.nodup g
  have b : B.Nodup := List.filter_sublist.nodup g
  have x : (cap (two V W U) E).length = (cap B W).length :=
    cardtrans (List.filter_sublist.nodup (two_nd _ dv)) (List.filter_sublist.nodup b)
      (by intro u; simp only [B,G,inc,indf,ltwo];grind)
  have y : (cap (one V U W) E).length = (diff B W).length :=
    cardtrans (List.filter_sublist.nodup (one_nd _ dv)) (List.filter_sublist.nodup b)
      (by intro u; simp only [B,G,inc,indf,lone];grind)
  have z : (cap (one W U V) E).length = (cap I W).length :=
    cardtrans (List.filter_sublist.nodup (one_nd _ dw)) (List.filter_sublist.nodup i)
      (by intro u; simp only [I,G,inc,indf,lone];grind)
  refine ⟨F,?_,?_⟩
  · have t1 : (cap E U).length + G.length = E.length := sizes E U
    have t2 : B.length + I.length = G.length := sizes G V
    have t3 := sizes B W
    have t4 : (cap I W).length + F.length = I.length := sizes I W
    omega
  · intro u hu
    have oo : u ∈ three U V W → u ∉ E := o u
    have qq : u ∈ two U W V → u ∉ E := q u
    have rr : u ∈ two U V W → u ∉ E := r u
    simp only [F,I,G,inc,indf,lone,ltwo,lthree] at *
    grind

def Pairing (U V W E : List α) (u v : α) :=
  u ∈ three U V W ∧ v ∈ E ∨ u ∈ cap (two V W U) E ∧
   (v ∈ two U W V ∨ v ∈ two U V W ∨ v ∈ one U V W) ∨
   u ∈ two V W U ∧ v ∈ cap (one U V W) E ∨
   u ∈ two U W V ∧ v ∈ cap (one V U W) E ∨
   u ∈ two U V W ∧ v ∈ cap (one W U V) E

theorem pairs (U V W E : List α)
    (o : Miss (three U V W) E) (q : Miss (two U W V) E)
    (r : Miss (two U V W) E) (u v : α)
    (x : u ∈ U ∨ v ∈ U) (y : u ∈ V ∨ v ∈ V) (z : u ∈ W ∨ v ∈ W)
    (e : u ∈ E ∨ v ∈ E) :
    Pairing U V W E u v ∨ Pairing U V W E v u := by
  have oo : u ∈ three U V W → u ∉ E := o u
  have qq : u ∈ two U W V → u ∉ E := q u
  have rr : u ∈ two U V W → u ∉ E := r u
  have oo' : v ∈ three U V W → v ∉ E := o v
  have qq' : v ∈ two U W V → v ∉ E := q v
  have rr' : v ∈ two U V W → v ∉ E := r v
  simp only [Pairing,inc,lone,ltwo,lthree] at *
  grind

#print axioms pairs
#print axioms traces
end Hyper.Pack7

-- ===== Budget.lean =====
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
namespace Hyper.Pack7

def Light (k e p q r s : Nat) :=
    p+q+r ≤ s ∧ k+p+q ≤ 2*s ∧ k+q+r ≤ 2*s ∧ k+r+p ≤ 2*s ∧
    3*p+2*k ≤ 4*s+e ∧ 3*q+2*k ≤ 4*s+e ∧ 3*r+2*k ≤ 4*s+e ∧
    k+p+q+r ≤ 3*s
def Heavy (k e p q r s : Nat) :=
    s ≤ p+q+r ∧ q+r ≤ s ∧ k+2*q ≤ 2*s+e ∧ k+2*r ≤ 2*s+e ∧
    p ≤ s ∧ k+p+q ≤ 2*s ∧ k+p+r ≤ 2*s ∧ 3*p+2*k ≤ 4*s+e ∧ 2*k+2*p+q+r ≤ 4*s+e

variable {α : Type} [DecidableEq α]

def Fits (P Q R A B D E : List α) (s : Nat) :=
  ∃ X Y Z : List α, X.length ≤ s ∧ Y.length ≤ s ∧ Z.length ≤ s ∧
   (∀ v ∈ E, In3 X Y Z v) ∧
   (∀ u ∈ cap P E, ∀ v ∈ Q++R++A, Join X Y Z u v) ∧
   Bi X Y Z P (cap A E) ∧ Bi X Y Z Q (cap B E) ∧ Bi X Y Z R (cap D E)

theorem fit {P Q R A B D E F : List α} {s e k : Nat}
    (w : (cap P E).length + (cap A E).length + (cap B E).length + (cap D E).length +
       F.length = k)
    (ww : ∀ u ∈ E, u ∈ cap P E ∨ u ∈ cap A E ∨ u ∈ cap B E ∨ u ∈ cap D E ∨ u ∈ F)
    (a : A.length+Q.length+R.length+e=k)
    (b : B.length+P.length+R.length+e=k)
    (d : D.length+P.length+Q.length+e=k)
    (capH : (cap P E).length + min P.length (s-Q.length-R.length) ≤ P.length)
    (good : Light k e P.length Q.length R.length s ∨ Heavy k e P.length Q.length R.length s) :
    Fits P Q R A B D E s := by
  have ca := sizes A E
  have cb := sizes B E
  have cd := sizes D E
  rcases good with small|big
  · unfold Light at small
    have h0 : (cap P E).length = 0 := by omega
    have h1 : cap P E = [] := List.length_eq_zero_iff.mp h0
    obtain ⟨X,Y,Z,x,y,z,h,g,j,i,_⟩ := packSmall (s:=s) P (cap A E) Q (cap B E) R (cap D E) F
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨X,Y,Z,x,y,z,?_,?_,g,j,i⟩
    · intro u hu
      have := ww u hu
      apply h u
      simp only [h1,List.not_mem_nil,false_or,List.mem_append] at *
      grind
    · intro u hu
      simp [h1] at hu
  · unfold Heavy at big
    have c : (cap P E).length+s ≤ P.length+Q.length+R.length := by omega
    have pp := sizes P E
    let t := s-(cap P E).length
    let L := diff A E ++ F
    have rem : L.length = (diff A E).length + F.length := List.length_append
    have eq : t + (cap P E).length = s := by unfold t;omega
    have sol : Solution t (diff P E) (cap A E) Q (cap B E) R (cap D E) L := by
      by_cases ov : t < (diff P E).length + (cap A E).length
      · apply overload _ _ _ _ _ _ _ ov <;> omega
      · apply plain <;> omega
    obtain ⟨I,J,K,i,j,z,m,g,h,l,m'⟩ := sol
    let X := cap P E ++ I
    let Y := cap P E ++ J
    let Z := cap P E ++ K
    have up : ∀ u, In3 I J K u → In3 X Y Z u := by
      intro u
      simp only [In3,X,Y,Z,List.mem_append]
      grind
    have duo : ∀ u v, Join I J K u v → Join X Y Z u v := by
      intro u v
      simp only [Join,X,Y,Z,List.mem_append]
      grind
    have keep : ∀ u ∈ cap P E, ∀ v, In3 I J K v → Join X Y Z u v := by
      intro u hu v
      simp only [Join,X,Y,Z,List.mem_append,In3,hu]
      grind
    refine ⟨X,Y,Z,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold X; rw [List.length_append]; omega
    · unfold Y; rw [List.length_append]; omega
    · unfold Z; rw [List.length_append]; omega
    · intro u hu
      rcases ww u hu with f|f|f|f|f
      · exact .inl (by simp [X,f])
      · exact up u (m u (by simp [f]))
      · exact up u (m u (by simp [f]))
      · exact up u (m u (by simp [f]))
      · exact up u (m u (by simp [L,f]))
    · intro u hu v hv
      apply keep u hu
      simp only [List.mem_append] at hv
      rcases hv with (f|f)|f
      · exact m' v (by simp [f])
      · exact m' v (by simp [f])
      · exact m v (by simp only [L,List.mem_append,inc,indf];grind)
    · intro u hu v hv
      by_cases e' : u ∈ E
      · exact keep u (inc.mpr ⟨hu,e'⟩) v (m v (by simp [hv]))
      exact duo u v (g u (indf.mpr ⟨hu,e'⟩) v hv)
    · exact fun u hu v hv => duo u v (h u hu v hv)
    · exact fun u hu v hv => duo u v (l u hu v hv)

theorem hit3 {P Q R A B D E : List α} {s : Nat}
   (fit' : Fits P Q R A B D E s) (O : List α) :
   ∃ X Y Z : List α, X.length ≤ O.length+s ∧ Y.length ≤ O.length+s ∧ Z.length ≤ O.length+s ∧
   (∀ u v : α, (u ∈ O ∧ v ∈ E ∨ u ∈ cap P E ∧
     (v ∈ Q ∨ v ∈ R ∨ v ∈ A) ∨
     u ∈ P ∧ v ∈ cap A E ∨ u ∈ Q ∧ v ∈ cap B E ∨ u ∈ R ∧ v ∈ cap D E) →
      Join X Y Z u v) := by
  obtain ⟨X,Y,Z,x,y,z,e,h,g,j,l⟩ := fit'
  refine ⟨O++X,O++Y,O++Z,by rw [List.length_append];omega,
    by rw [List.length_append];omega,by rw [List.length_append];omega,?_⟩
  intro u v hv
  have expand : Join X Y Z u v → Join (O++X) (O++Y) (O++Z) u v := by
    simp only [Join,List.mem_append]
    grind
  rcases hv with ⟨t,tt⟩|⟨t,tt⟩|⟨t,tt⟩|⟨t,tt⟩|⟨t,tt⟩
  · have ev := e v tt
    simp only [In3,Join,List.mem_append] at *
    grind
  · exact expand (h u t v (by simp only [List.mem_append];grind))
  · exact expand (g u t v tt)
  · exact expand (j u t v tt)
  · exact expand (l u t v tt)
#print axioms hit3
#print axioms fit
end Hyper.Pack7

-- ===== Seven.lean =====
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
theorem profile {H : List (List α)} {k s : Nat}
    (uni : Uniform H k) (loc : Local H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (ok : Light k (three U V W).length (two V W U).length (two U W V).length (two U V W).length s ∨
         Heavy k (three U V W).length (two V W U).length (two U W V).length (two U V W).length s) :
    Bound H ((three U V W).length + s) := by
  apply Classical.byContradiction
  intro hn
  have bad := avoid_of_not hn
  obtain ⟨du,lu⟩ := uni U hu
  obtain ⟨dv,lv⟩ := uni V hv
  obtain ⟨dw,lw⟩ := uni W hw
  let O := three U V W
  let P := two V W U
  let Q := two U W V
  let R := two U V W
  let n := min P.length (s-Q.length-R.length)
  have qr : Q.length + R.length ≤ s := by
    unfold Q R
    unfold Light Heavy at ok
    omega
  obtain ⟨E,he,m⟩ := bad (O ++ Q ++ R ++ P.take n) (by
    change _ ≤ O.length+s
    simp only [List.length_append,List.length_take]
    unfold n
    omega)
  have o : Miss O E := fun u h => m u (by simp [h])
  have q : Miss Q E := fun u h => m u (by simp [h])
  have r : Miss R E := fun u h => m u (by simp [h])
  have pp : Miss (P.take n) E := fun u h => m u (by simp [h])
  have cp : (cap P E).length + n ≤ P.length :=
    boundTrace (A:=P) (two_nd U dv) (by unfold n;omega) pp
  obtain ⟨de,le⟩ := uni E he
  obtain ⟨F,f,g⟩ := traces E U V W de du dv dw o q r
  obtain ⟨_,_,_,a,b,d⟩ := trilen U V W du dv dw
  rw [le] at f
  rw [lu] at a
  rw [lv] at b
  rw [lw] at d
  obtain ⟨X,Y,Z,x,y,z,hits⟩ := hit3 (fit f g (by rw [Nat.add_right_comm _ _ (two U V W).length]; exact a)
    (by rw [Nat.add_right_comm _ _ (two U V W).length]; exact b)
    (by rw [Nat.add_right_comm _ _ (two U W V).length]; exact d) cp ok) O
  obtain ⟨I,hi,mi⟩ := bad X x
  obtain ⟨J,hj,mj⟩ := bad Y y
  obtain ⟨K,hk,mk⟩ := bad Z z
  obtain ⟨u,v,h⟩ := loc [U,V,W,E,I,J,K] (by simp [hu,hv,hw,he,hi,hj,hk]) (by simp) (by simp)
  have hh := pairs U V W E o q r u v (h U (by simp)) (h V (by simp)) (h W (by simp)) (h E (by simp))
  have t : Join X Y Z u v := hh.elim (hits u v) (fun g => (hits v u g).flip)
  rcases t with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact (h I (by simp)).elim (mi u i) (mi v j)
  · exact (h J (by simp)).elim (mj u i) (mj v j)
  · exact (h K (by simp)).elim (mk u i) (mk v j)

-- Largest intersection x, remaining sizes y,z. e is the triple intersection.
def Condition (k x y z T : Nat) :=
  y ≤ x ∧ z ≤ x ∧ k+x+y ≤ 2*T ∧ k+x+z ≤ 2*T ∧ 3*x+2*k ≤ 4*T

theorem convertProfile {k x y z e p q r T : Nat}
    (x1 : x=e+p) (y1 : y=e+q) (z1 : z=e+r) (b : p+q+e ≤ k)
    (c : p+r+e ≤ k) (ok : Condition k x y z T) :
    e ≤ T ∧ (Light k e p q r (T-e) ∨ Heavy k e p q r (T-e)) := by
  unfold Condition at ok
  constructor
  · omega
  · by_cases low : x+y+z ≤ T+2*e
    · left; unfold Light; omega
    · right; unfold Heavy; omega

theorem improved {H : List (List α)} {k T : Nat}
    (uni : Uniform H k) (loc : LocalSets H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (ok : Condition k (cap V W).length (cap U W).length (cap U V).length
          T) : TauLE H T := by
  obtain ⟨du,lu⟩ := uni U hu
  obtain ⟨dv,lv⟩ := uni V hv
  obtain ⟨dw,lw⟩ := uni W hw
  obtain ⟨x,y,z,_,b,d⟩ := trilen U V W du dv dw
  obtain ⟨le,p⟩ := convertProfile x y z (by omega) (by omega) ok
  have r := profile uni (liftLocal loc) hu hv hw p
  rw [Nat.add_sub_of_le le] at r
  exact liftBound r

theorem maximumPair {H : List (List α)} {k X : Nat}
    (uni : Uniform H k) (loc : LocalSets H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (x : (cap V W).length ≤ X) (y : (cap U W).length ≤ X) (z : (cap U V).length ≤ X) :
    TauLE H (X+(k+1)/2) := by
  have a := inclen (uni U hu).1 (uni V hv).1
  have b := inclen (uni U hu).1 (uni W hw).1
  have c := inclen (uni V hv).1 (uni W hw).1
  by_cases px : (cap U W).length ≤ (cap V W).length ∧ (cap U V).length ≤ (cap V W).length
  · exact improved uni loc hu hv hw (by unfold Condition;omega)
  by_cases py : (cap U V).length ≤ (cap U W).length
  · exact improved uni loc hv hu hw (by unfold Condition;omega)
  · exact improved uni loc hw hu hv (by unfold Condition;omega)

#print axioms improved
#print axioms maximumPair
end Hyper.Pack7

-- ===== Refined.lean =====
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
namespace Hyper.Pack7
variable {α : Type}

-- Duplicate P, split A between first and third block. No change to Q,B.
theorem side {s : Nat} (P A Q B R D W : List α)
    (over : s < P.length+A.length)
    (s1 : P.length ≤ s)
    (s2 : Q.length+B.length ≤ s)
    (s3 : 2*P.length+A.length + R.length+D.length ≤ 2*s)
    (s4 : 2*P.length+A.length+Q.length+B.length+R.length+D.length+W.length ≤ 3*s) :
    Solution s P A Q B R D W := by
  let i := s-P.length
  let X := P ++ A.take i
  let Y := Q ++ B
  let Z := R ++ D ++ P ++ A.drop i
  have hx : X.length = s := by
    simp only [X,i,List.length_append,List.length_take]; omega
  have hy : Y.length = Q.length + B.length := List.length_append
  have hz : Z.length = R.length+D.length+P.length+(A.length-i) := by
    simp only [Z,List.length_append,List.length_drop]
  obtain ⟨U,V,L,u,v,l,x,y,z,w⟩ := fill (s:=s) X Y Z W (by omega)
    (by omega) (by unfold i at *;omega) (by unfold i at *;omega)
  refine ⟨U,V,L,u,v,l,?_,?_,?_,?_,?_⟩
  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ((ha|ha)|ha)|ha
    · rw [← List.take_append_drop i A] at ha
      rcases List.mem_append.mp ha with ha|ha
      · exact .inl (x (by simp [X,ha]))
      · exact .inr (.inr (z (by simp [Z,ha])))
    · exact .inr (.inl (y (by simp [Y,ha])))
    · exact .inr (.inr (z (by simp [Z,ha])))
    · exact w a ha
  · intro a ha b hb
    rw [← List.take_append_drop i A] at hb
    rcases List.mem_append.mp hb with hb|hb
    · exact .inl ⟨x (by simp [X,ha]),x (by simp [X,hb])⟩
    · exact .inr (.inr ⟨z (by simp [Z,ha]),z (by simp [Z,hb])⟩)
  · exact fun _ ha _ hb => .inr (.inl ⟨y (by simp [Y,ha]),y (by simp [Y,hb])⟩)
  · exact fun _ ha _ hb => .inr (.inr ⟨z (by simp [Z,ha]),z (by simp [Z,hb])⟩)
  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha|ha)|ha
    · exact .inl (x (by simp [X,ha]))
    · exact .inr (.inl (y (by simp [Y,ha])))
    · exact .inr (.inr (z (by simp [Z,ha])))

theorem now {k s h p a q b r d w t n : Nat}
   (k1 : 4*k ≤ 5*s) (k2 : k+2*q ≤ 2*s) (k3 : k+2*r ≤ 2*s) (k4 : 2*k+3*p ≤ 4*s)
   (k5 : k ≤ s+p) (k6 : r ≤ q)
   (trace : h + a + b + d + n = k)
   (pf : a+w+q+r=k)
   (hf : h+min p (s-q-r) ≤ p)
   (bf : b+(s-p-q-r)+p+r ≤ k)
   (df : d+p+q ≤ k)
   (ht : t=s-h) :
   h ≤ p ∧ p-h ≤ t ∧ q+b ≤ t ∧ r+d ≤ t ∧
   p-h+a+q+b+r+d+w ≤ 3*t ∧
   3*(p-h)+2*a+q+b+r+d+w ≤ 4*t ∧
   ((2*t < p-h+a+q+b) → 2*(p-h)+a+r+d ≤ 2*t) ∧
   ((2*t < p-h+a+r+d) → 2*(p-h)+a+q+b ≤ 2*t) := by
  have L : h ≤ p ∧ h+s ≤ max s (p+q+r) := by omega
  have M : h+b ≤ k+q-s ∧ h+d+r ≤ s := by omega
  have N : h+3*k ≤ 4*s := by omega
  omega

theorem solve {s : Nat} (P A Q B R D W : List α)
   (req : P.length ≤ s ∧ Q.length+B.length ≤ s ∧ R.length+D.length ≤ s ∧
   P.length+A.length+Q.length+B.length+R.length+D.length+W.length ≤ 3*s ∧
   3*P.length+2*A.length+Q.length+B.length+R.length+D.length+W.length ≤ 4*s ∧
   ((2*s < P.length+A.length+Q.length+B.length) → 2*P.length+A.length+R.length+D.length ≤ 2*s) ∧
   ((2*s < P.length+A.length+R.length+D.length) → 2*P.length+A.length+Q.length+B.length ≤ 2*s)) :
   Solution s P A Q B R D W := by
  by_cases ov : s < P.length+A.length
  · have e : 2*P.length+A.length+Q.length+B.length+R.length+D.length+W.length ≤ 3*s := by omega
    by_cases c : 2*s < P.length+A.length+Q.length+B.length
    · exact side P A Q B R D W ov req.1 req.2.1 (req.2.2.2.2.2.1 c) e
    by_cases d : 2*s < P.length+A.length+R.length+D.length
    · obtain ⟨X,Y,Z,x,y,z,m,pp,rr,qq,g⟩ := side P A R D Q B W ov req.1 req.2.2.1 (req.2.2.2.2.2.2 d) (by omega)
      refine ⟨X,Y,Z,x,y,z,fun u hu => m u ?_,pp,qq,rr,fun u hu => g u ?_⟩ <;>
        simp only [List.mem_append] at * <;> grind
    exact overload P A Q B R D W ov req.1 (by omega) (by omega) req.2.2.2.2.1
  exact plain P A Q B R D W (by omega) req.2.1 req.2.2.1 req.2.2.2.1

#print axioms now
#print axioms solve
end Hyper.Pack7

-- ===== Good.lean =====
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
theorem doubleFit {P Q R A B D E F : List α} {s k : Nat}
    (w : (cap P E).length + (cap A E).length + (cap B E).length + (cap D E).length +
       F.length = k)
    (a : A.length+Q.length+R.length=k)
    (b : (cap B E).length+(s-P.length-Q.length-R.length)+P.length+R.length ≤ k)
    (d : D.length+P.length+Q.length=k)
    (capH : (cap P E).length + min P.length (s-Q.length-R.length) ≤ P.length)
    (k1 : 4*k ≤ 5*s) (k2 : k+2*Q.length ≤ 2*s) (k3 : k+2*R.length ≤ 2*s)
    (k4 : 2*k+3*P.length ≤ 4*s)
    (k5 : k ≤ s+P.length) (k6 : R.length ≤ Q.length) :
    ∃ X Y Z : List α, X.length ≤ s ∧ Y.length ≤ s ∧ Z.length ≤ s ∧
     (∀ u ∈ cap P E, ∀ v ∈ Q++R++A, Join X Y Z u v) ∧
     Bi X Y Z P (cap A E) ∧ Bi X Y Z Q (cap B E) ∧ Bi X Y Z R (cap D E) := by
    have ca := sizes A E
    have cd := sizes D E
    have pp := sizes P E
    let t := s-(cap P E).length
    let L := diff A E
    have th := now (w:=L.length) (t:=t) k1 k2 k3 k4 k5 k6 w
      (by unfold L;omega) capH b (by omega) rfl
    have eq : t + (cap P E).length = s := by unfold t;omega
    have sol : Solution t (diff P E) (cap A E) Q (cap B E) R (cap D E) L := by
      have dh : (diff P E).length = P.length - (cap P E).length := by omega
      apply solve
      rw [dh]
      exact th.2
    obtain ⟨I,J,K,i,j,z,m,g,h,l,m'⟩ := sol
    let X := cap P E ++ I
    let Y := cap P E ++ J
    let Z := cap P E ++ K
    have duo : ∀ u v, Join I J K u v → Join X Y Z u v := by
      intro u v
      simp only [Join,X,Y,Z,List.mem_append]
      grind
    have keep : ∀ u ∈ cap P E, ∀ v, In3 I J K v → Join X Y Z u v := by
      intro u hu v
      simp only [Join,X,Y,Z,List.mem_append,In3,hu]
      grind
    refine ⟨X,Y,Z,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold X; rw [List.length_append]; omega
    · unfold Y; rw [List.length_append]; omega
    · unfold Z; rw [List.length_append]; omega
    · intro u hu v hv
      apply keep u hu
      simp only [List.mem_append] at hv
      rcases hv with (f|f)|f
      · exact m' v (by simp [f])
      · exact m' v (by simp [f])
      · exact m v (by simp only [L,List.mem_append,inc,indf];grind)
    · intro u hu v hv
      by_cases e' : u ∈ E
      · exact keep u (inc.mpr ⟨hu,e'⟩) v (m v (by simp [hv]))
      exact duo u v (g u (indf.mpr ⟨hu,e'⟩) v hv)
    · exact fun u hu v hv => duo u v (h u hu v hv)
    · exact fun u hu v hv => duo u v (l u hu v hv)


theorem paired {H : List (List α)} {k s : Nat}
    (uni : Uniform H k) (loc : Local H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (zero : (three U V W).length=0)
    (k1 : 4*k ≤ 5*s) (ks : s ≤ k)
    (k2 : k+2*(two U W V).length ≤ 2*s)
    (k4 : 2*k+3*(two V W U).length ≤ 4*s)
    (k5 : k ≤ s+(two V W U).length) (k6 : (two U V W).length ≤ (two U W V).length) :
    Bound H s := by
  apply Classical.byContradiction
  intro hn
  have bad := avoid_of_not hn
  obtain ⟨du,lu⟩ := uni U hu
  obtain ⟨dv,lv⟩ := uni V hv
  obtain ⟨dw,lw⟩ := uni W hw
  let P := two V W U
  let Q := two U W V
  let R := two U V W
  let B := one V U W
  let n := min P.length (s-Q.length-R.length)
  let i := s-P.length-Q.length-R.length
  obtain ⟨_,_,_,a,b,d⟩ := trilen U V W du dv dw
  rw [lu,zero] at a
  rw [lv,zero] at b
  rw [lw,zero] at d
  obtain ⟨E,he,m⟩ := bad (Q ++ R ++ P.take n ++ B.take i) (by
    simp only [List.length_append,List.length_take]
    unfold n i
    unfold Q R
    omega)
  have emp := List.length_eq_zero_iff.mp zero
  have o : Miss (three U V W) E := by simp [Miss,emp]
  have q : Miss Q E := fun u h => m u (by simp [h])
  have r : Miss R E := fun u h => m u (by simp [h])
  have pp : Miss (P.take n) E := fun u h => m u (by simp [h])
  have bb : Miss (B.take i) E := fun u h => m u (by simp [h])
  have cp : (cap P E).length + n ≤ P.length :=
    boundTrace (A:=P) (two_nd U dv) (by unfold n;omega) pp
  have cb : (cap B E).length + i ≤ B.length :=
    boundTrace (A:=B) (one_nd W dv) (by unfold i P Q R B;omega) bb
  obtain ⟨de,le⟩ := uni E he
  obtain ⟨F,f,_⟩ := traces E U V W de du dv dw o q r
  rw [le] at f
  obtain ⟨X,Y,Z,x,y,z,hp,h1,h2,h3⟩ := doubleFit (Q:=two U W V) (R:=two U V W) (P:=two V W U) f (s:=s)
    (by omega) (by unfold i B P Q R at cb;omega) (by omega) cp k1 k2 (by omega) k4 k5 k6
  have hits : ∀ u v : α, Pairing U V W E u v → Join X Y Z u v := by
    intro u v h
    rcases h with h|⟨t,t'⟩|⟨t,t'⟩|⟨t,t'⟩|⟨t,t'⟩
    · simp [emp] at h
    · exact hp u t v (by simp only [List.mem_append];grind)
    · exact h1 u t v t'
    · exact h2 u t v t'
    · exact h3 u t v t'
  obtain ⟨I,hi,mi⟩ := bad X x
  obtain ⟨J,hj,mj⟩ := bad Y y
  obtain ⟨K,hk,mk⟩ := bad Z z
  obtain ⟨u,v,h⟩ := loc [U,V,W,E,I,J,K] (by simp [hu,hv,hw,he,hi,hj,hk]) (by simp) (by simp)
  have hh := pairs U V W E o q r u v (h U (by simp)) (h V (by simp)) (h W (by simp)) (h E (by simp))
  have t : Join X Y Z u v := hh.elim (hits u v) (fun g => (hits v u g).flip)
  rcases t with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact (h I (by simp)).elim (mi u i) (mi v j)
  · exact (h J (by simp)).elim (mj u i) (mj v j)
  · exact (h K (by simp)).elim (mk u i) (mk v j)


theorem goodRefinement {H : List (List α)} {k T : Nat}
    (uni : Uniform H k) (loc : LocalSets H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (good : Miss (cap U V) W)
    (xy : (cap U W).length ≤ (cap V W).length)
    (yz : (cap U V).length ≤ (cap U W).length)
    (floor : 4*k ≤ 5*T)
    (small : k+2*(cap U W).length ≤ 2*T)
    (large : 2*k+3*(cap V W).length ≤ 4*T) : TauLE H T := by
  have zero : (three U V W).length=0 := by
    apply List.length_eq_zero_iff.mpr
    cases c : three U V W with
    | nil => rfl
    | cons v t =>
      have h : v ∈ three U V W := by simp [c]
      obtain ⟨u',v',w'⟩ := lthree.mp h
      exact (good v (inc.mpr ⟨u',v'⟩) w').elim
  obtain ⟨du,lu⟩ := uni U hu
  obtain ⟨dv,lv⟩ := uni V hv
  obtain ⟨dw,lw⟩ := uni W hw
  obtain ⟨x,y,z,_,_,d⟩ := trilen U V W du dv dw
  by_cases h : k ≤ T+(cap V W).length ∧ T ≤ k
  · apply liftBound
    exact paired uni (liftLocal loc) hu hv hw zero floor h.2 (by omega) (by omega)
      (by omega) (by omega)
  · exact improved uni loc hu hv hw (by unfold Condition;omega)

#print axioms goodRefinement
end Hyper.Pack7

-- ===== CoreCases.lean =====
set_option maxHeartbeats 13000000
set_option maxRecDepth 7000

namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]

def Params (k e p q r s : Nat) :=
  r ≤ q ∧ q ≤ p ∧ 3*k ≤ 4*(s+e) ∧ k+2*q ≤ 2*s ∧
   2*k+3*p ≤ 4*s+e ∧ p+q+e ≤ k ∧
   (p+q+r ≤ s ∨ 2*p+q+r+2*k ≤ 4*s+e)
def want (k e p q r s : Nat) := k+q-(s+e+p+r)

theorem querySize {k e p q r s : Nat} (H : Params k e p q r s) :
    want k e p q r s + want k e p r q s + q + r + min p (s-q-r) ≤ s ∧
    want k e p q r s + e+p+r ≤ k ∧ want k e p r q s + e+p+q ≤ k := by
  unfold Params at H
  unfold want
  omega

theorem coreCounts {k e p q r s h a b d n m w t : Nat}
   (cond : Params k e p q r s)
   (trace : h+a+b+d+n=k)
   (pf : a+m+q+r+e=k)
   (hf : h+min p (s-q-r) ≤ p)
   (bf : b+want k e p q r s+p+r+e ≤ k)
   (df : d+want k e p r q s+p+q+e ≤ k)
   (wf : w = if p+q+r ≤ s then n else m+n)
   (ht : t=s-h) :
   h ≤ p ∧ p-h ≤ t ∧ q+b ≤ t ∧ r+d ≤ t ∧
   p-h+a+q+b+r+d+w ≤ 3*t ∧
   3*(p-h)+2*a+q+b+r+d+w ≤ 4*t ∧
   ((2*t < p-h+a+q+b) → 2*(p-h)+a+r+d ≤ 2*t) ∧
   ((2*t < p-h+a+r+d) → 2*(p-h)+a+q+b ≤ 2*t) := by
  rcases cond with ⟨v,u,j,x,y,z,a0⟩
  have p0 : p≤s ∧ q+r≤s := by omega
  have h0 : h≤p ∧ (p+q+r ≤ s → h=0) ∧ (s ≤ p+q+r → h+s ≤ p+q+r) := by
    clear wf a0
    omega
  clear hf
  have c1 : h+q+b≤s := by
    clear a0 wf
    unfold want at bf
    by_cases m : p+q+r ≤ s <;> omega
  have c2 : h+r+d≤s := by
    clear a0 wf
    unfold want at df
    by_cases m : p+q+r ≤ s <;> omega
  clear bf df
  have w1 : w≤m+n := by split at wf <;> omega
  have n1 : p+a+q+b+r+d+w+2*h ≤ 3*s := by
    split at wf <;> omega
  clear wf a0
  omega

#print axioms querySize
#print axioms coreCounts
end Hyper.Pack7

-- ===== CoreRefined.lean =====
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
theorem coreFit {P Q R A B D E F : List α} {s k e : Nat}
    (w : (cap P E).length + (cap A E).length + (cap B E).length + (cap D E).length +
       F.length = k)
    (ww : ∀ u ∈ E, u ∈ cap P E ∨ u ∈ cap A E ∨ u ∈ cap B E ∨ u ∈ cap D E ∨ u ∈ F)
    (a : A.length+Q.length+R.length+e=k)
    (b : (cap B E).length+want k e P.length Q.length R.length s+P.length+R.length+e ≤ k)
    (d : (cap D E).length+want k e P.length R.length Q.length s+P.length+Q.length+e ≤ k)
    (capH : (cap P E).length + min P.length (s-Q.length-R.length) ≤ P.length)
    (ok : Params k e P.length Q.length R.length s) :
    Fits P Q R A B D E s := by
    have ca := sizes A E
    have pp := sizes P E
    let t := s-(cap P E).length
    let L := if P.length+Q.length+R.length ≤ s then F else diff A E++F
    have wl : L.length = if P.length+Q.length+R.length ≤ s then F.length
        else (diff A E).length+F.length := by
      unfold L
      split <;> simp
    have th := coreCounts (m:=(diff A E).length) (t:=t) ok w (by omega) capH b d wl rfl
    have eq : t + (cap P E).length = s := by
      have hu : P.length ≤ s := by unfold Params at ok; omega
      unfold t;omega
    have sol : Solution t (diff P E) (cap A E) Q (cap B E) R (cap D E) L := by
      have dh : (diff P E).length = P.length - (cap P E).length := by omega
      apply solve
      rw [dh]
      exact th.2
    obtain ⟨I,J,K,i,j,z,m,g,h,l,m'⟩ := sol
    let X := cap P E ++ I
    let Y := cap P E ++ J
    let Z := cap P E ++ K
    have up : ∀ u, In3 I J K u → In3 X Y Z u := by
      intro u
      simp only [In3,X,Y,Z,List.mem_append]
      grind
    have duo : ∀ u v, Join I J K u v → Join X Y Z u v := by
      intro u v
      simp only [Join,X,Y,Z,List.mem_append]
      grind
    have keep : ∀ u ∈ cap P E, ∀ v, In3 I J K v → Join X Y Z u v := by
      intro u hu v
      simp only [Join,X,Y,Z,List.mem_append,In3,hu]
      grind
    refine ⟨X,Y,Z,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold X; rw [List.length_append]; omega
    · unfold Y; rw [List.length_append]; omega
    · unfold Z; rw [List.length_append]; omega
    · intro u hu
      rcases ww u hu with f|f|f|f|f
      · exact .inl (by simp [X,f])
      · exact up u (m u (by simp [f]))
      · exact up u (m u (by simp [f]))
      · exact up u (m u (by simp [f]))
      · exact up u (m u (by unfold L; split <;> simp [f]))
    · intro u hu v hv
      apply keep u hu
      simp only [List.mem_append] at hv
      rcases hv with (f|f)|f
      · exact m' v (by simp [f])
      · exact m' v (by simp [f])
      · have hpos : 0 < (cap P E).length :=
          List.length_pos_of_mem hu
        have hn : ¬ P.length + Q.length + R.length ≤ s := by omega
        exact m v (by unfold L; rw [ite_eq_right hn]; simp only [List.mem_append,inc,indf];grind)
    · intro u hu v hv
      by_cases e' : u ∈ E
      · exact keep u (inc.mpr ⟨hu,e'⟩) v (m v (by simp [hv]))
      exact duo u v (g u (indf.mpr ⟨hu,e'⟩) v hv)
    · exact fun u hu v hv => duo u v (h u hu v hv)
    · exact fun u hu v hv => duo u v (l u hu v hv)


theorem coreProfile {H : List (List α)} {k s : Nat}
    (uni : Uniform H k) (loc : Local H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (ok : Params k (three U V W).length (two V W U).length (two U W V).length (two U V W).length s) :
    Bound H ((three U V W).length + s) := by
  apply Classical.byContradiction
  intro hn
  have bad := avoid_of_not hn
  obtain ⟨du,lu⟩ := uni U hu
  obtain ⟨dv,lv⟩ := uni V hv
  obtain ⟨dw,lw⟩ := uni W hw
  let O := three U V W
  let P := two V W U
  let Q := two U W V
  let R := two U V W
  let B := one V U W
  let D := one W U V
  let n := min P.length (s-Q.length-R.length)
  let i := want k O.length P.length Q.length R.length s
  let j := want k O.length P.length R.length Q.length s
  obtain ⟨_,_,_,a,b,d⟩ := trilen U V W du dv dw
  rw [lu] at a
  rw [lv] at b
  rw [lw] at d
  obtain ⟨cost,ci,cj⟩ := querySize ok
  obtain ⟨E,he,m⟩ := bad (O ++ Q ++ R ++ P.take n ++ B.take i ++ D.take j) (by
    simp only [List.length_append,List.length_take]
    unfold n i j
    unfold O P Q R
    omega)
  have o : Miss O E := fun u h => m u (by simp [h])
  have q : Miss Q E := fun u h => m u (by simp [h])
  have r : Miss R E := fun u h => m u (by simp [h])
  have pp : Miss (P.take n) E := fun u h => m u (by simp [h])
  have bb : Miss (B.take i) E := fun u h => m u (by simp [h])
  have dd : Miss (D.take j) E := fun u h => m u (by simp [h])
  have cp : (cap P E).length + n ≤ P.length :=
    boundTrace (A:=P) (two_nd U dv) (by unfold n;omega) pp
  have cb : (cap B E).length + i ≤ B.length :=
    boundTrace (A:=B) (one_nd W dv) (by unfold i P Q R B O;omega) bb
  have cd : (cap D E).length + j ≤ D.length :=
    boundTrace (A:=D) (one_nd V dw) (by unfold j P Q R D O;omega) dd
  obtain ⟨de,le⟩ := uni E he
  obtain ⟨F,f,g⟩ := traces E U V W de du dv dw o q r
  rw [le] at f
  obtain ⟨X,Y,Z,x,y,z,hits⟩ := hit3 (coreFit (Q:=two U W V) (R:=two U V W) (P:=two V W U)
    (e:=(three U V W).length) (s:=s) f g
    (by omega) (by unfold i B P Q R O at cb;omega) (by unfold j D P Q R O at cd; omega) cp ok) O
  obtain ⟨I,hi,mi⟩ := bad X x
  obtain ⟨J,hj,mj⟩ := bad Y y
  obtain ⟨K,hk,mk⟩ := bad Z z
  obtain ⟨u,v,h⟩ := loc [U,V,W,E,I,J,K] (by simp [hu,hv,hw,he,hi,hj,hk]) (by simp) (by simp)
  have hh := pairs U V W E o q r u v (h U (by simp)) (h V (by simp)) (h W (by simp)) (h E (by simp))
  have t : Join X Y Z u v := hh.elim (hits u v) (fun g => (hits v u g).flip)
  rcases t with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact (h I (by simp)).elim (mi u i) (mi v j)
  · exact (h J (by simp)).elim (mj u i) (mj v j)
  · exact (h K (by simp)).elim (mk u i) (mk v j)



theorem coreRefinement {H : List (List α)} {k T : Nat}
    (uni : Uniform H k) (loc : LocalSets H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (xy : (cap U W).length ≤ (cap V W).length)
    (yz : (cap U V).length ≤ (cap U W).length)
    (floor : 3*k ≤ 4*T)
    (small : k+2*(cap U W).length ≤ 2*T)
    (large : 2*k+3*(cap V W).length ≤ 4*T)
    (scope : (cap V W).length+(cap U W).length+(cap U V).length ≤ T+2*(three U V W).length ∨
      2*(cap V W).length+(cap U W).length+(cap U V).length+2*k ≤ 4*T+(three U V W).length) :
    TauLE H T := by
  obtain ⟨du,lu⟩ := uni U hu
  obtain ⟨dv,lv⟩ := uni V hv
  obtain ⟨dw,lw⟩ := uni W hw
  obtain ⟨x,y,z,_,_,d⟩ := trilen U V W du dv dw
  have l : (three U V W).length ≤ T := by omega
  have f := coreProfile (s:=T-(three U V W).length) uni (liftLocal loc) hu hv hw
     (by unfold Params;omega)
  rw [Nat.add_sub_of_le l] at f
  exact liftBound f
#print axioms coreRefinement
end Hyper.Pack7

-- ===== Claims.lean =====
set_option maxHeartbeats 4000000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]

-- U,V,W are labelled to put the largest intersection opposite U and
-- the middle intersection opposite V.
theorem topTwo {H : List (List α)} {k : Nat}
    (uni : Uniform H k) (loc : LocalSets H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (xy : (cap U W).length ≤ (cap V W).length)
    (yz : (cap U V).length ≤ (cap U W).length) :
    TauLE H (max ((k+(cap V W).length+(cap U W).length+1)/2)
       ((2*k+3*(cap V W).length+3)/4)) :=
  improved uni loc hu hv hw (by unfold Condition; omega)

theorem middle {H : List (List α)} {k : Nat}
    (uni : Uniform H k) (loc : LocalSets H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (good : Miss (cap U V) W)
    (xy : (cap U W).length ≤ (cap V W).length)
    (yz : (cap U V).length ≤ (cap U W).length) :
    TauLE H (max ((4*k+4)/5) (max ((k+1)/2+(cap U W).length)
       ((2*k+3*(cap V W).length+3)/4))) :=
  goodRefinement uni loc hu hv hw good xy yz (by omega) (by omega) (by omega)

#print axioms topTwo
#print axioms middle

-- An explicit structural hypothesis giving the conjectured coefficient
-- with integer rounding alone. The hypothesis need not hold in general.
theorem quarter {H : List (List α)} {k : Nat}
    (uni : Uniform H k) (loc : LocalSets H 7)
    {U V W : List α} (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H)
    (xy : (cap U W).length ≤ (cap V W).length)
    (yz : (cap U V).length ≤ (cap U W).length)
    (small : 4*(cap U W).length ≤ k)
    (large : 3*(cap V W).length ≤ k)
    (total : 4*((cap V W).length+(cap U W).length+(cap U V).length)
      ≤ 3*k+8*(three U V W).length) : TauLE H ((3*k+3)/4) :=
  coreRefinement uni loc hu hv hw xy yz (by omega) (by omega) (by omega) (.inl (by omega))

#print axioms quarter
end Hyper.Pack7

-- ===== Stability.lean =====
/-
Erdős 644, I. Integer stability of the chosen triple.
Keven Crick · kevencrick@icloud.com
Variables are integers in cardinality units. Each capacity comparison is weak.
-/
set_option maxHeartbeats 1000000
namespace Stability

/-- Static 449. Put i,j,l points of x,y,z on masks 3,6,10.
The remaining pair points take mask 13. -/
def Fits449 (k t x y z : Int) : Prop :=
  ∃ i j l : Int, 0 ≤ i ∧ i ≤ x ∧ 0 ≤ j ∧ j ≤ y ∧ 0 ≤ l ∧ l ≤ z ∧
  i+j+l ≤ t ∧ k+x-j-l ≤ t ∧ k+y-i-l ≤ t ∧ k+z-i-j ≤ t

/-- 448 with d=0. b0 points of b and c0 of the residual singleton
population are placed in the first block. -/
def Fits448 (k t x y z h a b : Int) : Prop :=
  ∃ b0 c0 : Int, 0 ≤ b0 ∧ b0 ≤ b ∧ 0 ≤ c0 ∧ c0 ≤ k-y-z-a ∧
    h+y+z+b0+c0 ≤ t ∧ x+a+(k-y-z-a-c0) ≤ t ∧ y+(b-b0) ≤ t

/-- 2047 with d=0. i points of z go to block one. j points of a go
to block two. Distribute all remaining singleton points freely. -/
def Fits2047 (k t x y z h a b : Int) : Prop :=
  ∃ i j u v w : Int, 0 ≤ i ∧ i ≤ z ∧ 0 ≤ j ∧ j ≤ a ∧
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=k-y-z-a ∧
    h+y+b+i+u ≤ t ∧ x+z-i+j+v ≤ t ∧ x+a-j+w ≤ t

/-- 882 with h=0. i points of x go to blocks 1 and 2. j of a to 1. -/
def Fits882 (t x y z a b d : Int) : Prop :=
  ∃ i j : Int, 0 ≤ i ∧ i ≤ x ∧ 0 ≤ j ∧ j ≤ a ∧
    x+j ≤ t ∧ y+b+i+a-j ≤ t ∧ z+d+(x-i)+a-j ≤ t

theorem fill3 (u v w q : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hq : 0 ≤ q) (ht : q ≤ u+v+w) :
    ∃ i j l : Int, 0 ≤ i ∧ i ≤ u ∧ 0 ≤ j ∧ j ≤ v ∧ 0 ≤ l ∧ l ≤ w ∧ i+j+l=q := by
  refine ⟨min u q, min v (q-min u q), q-min u q-min v (q-min u q), ?_⟩
  omega

theorem fit449 {k t x y z : Int} (xy : x ≥ y) (yz : y ≥ z) (nz : z ≥ 0)
    (ht : t ≥ 0) (hx : x ≤ 2*t-k) (hs : x+y+z ≤ 5*t-3*k)
    (hy : 2*y ≥ 2*t-k) (hg : x+y-z ≤ 3*t-2*k) :
    Fits449 k t x y z := by
  have H := fill3 (2*t-k-x) (2*t-k-y) (min z (2*t-k-z)) t
  have m : t ≤ x+y+z := by omega
  obtain ⟨i,j,l,hi,hxi,hj,hyj,hl,hzl,hh⟩ := H (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨i,j,l,by omega⟩

theorem mirror449 {k t x y z : Int} (F : Fits449 k t x y z) : Fits449 k t x z y := by
  obtain ⟨i,j,l,u⟩ := F
  exact ⟨i,l,j,by omega⟩

theorem fit448 {k t x y z h a b : Int} (hb : 0 ≤ b) (hc : 0 ≤ k-y-z-a)
    (e1 : h+y+z ≤ t) (e2 : x+a ≤ t) (e3 : y ≤ t)
    (e12 : h+k+x ≤ 2*t) (e13 : h+2*y+z+b ≤ 2*t)
    (e123 : h+y+k+b+x ≤ 3*t) :
    Fits448 k t x y z h a b := by
  exact ⟨max 0 (y+b-t),max 0 (x+k-y-z-t),by omega⟩

theorem fit2047 {k t x y z h a b : Int} (hz : z ≥ 0) (ha : a ≥ 0) (hc : 0 ≤ k-y-z-a)
    (e1 : h+y+b ≤ t) (_e2 : x ≤ t)
    (e23 : a+2*x ≤ 2*t) (e12 : h+y+z+b+x ≤ 2*t)
    (e123 : h+k+b+2*x ≤ 3*t) :
    Fits2047 k t x y z h a b := by
  let i := min z (t-h-y-b)
  let j := max 0 (x+a-t)
  have hi : 0 ≤ i ∧ i ≤ z := by unfold i; omega
  have hj : 0 ≤ j ∧ j ≤ a := by unfold j; omega
  have v1 : 0 ≤ t-(h+y+b+i) := by unfold i; omega
  have v2 : 0 ≤ t-(x+z-i+j) := by unfold i j; omega
  have v3 : 0 ≤ t-(x+a-j) := by unfold j; omega
  obtain ⟨u,v,w,h1,h2,h3,h4,h5,h6,h7⟩ := fill3 _ _ _ _ v1 v2 v3 hc (by omega)
  exact ⟨i,j,u,v,w,by omega⟩

theorem fit882 {t x y z a b d : Int} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : x ≤ t)
    (hb : y+b ≤ t) (hd : z+d ≤ t) (hbd : x+y+z+b+d ≤ 2*t)
    (hab : x+y+a+b ≤ 2*t) (had : x+z+a+d ≤ 2*t)
    (hall : 3*x+y+z+2*a+b+d ≤ 4*t) :
    Fits882 t x y z a b d := by
  exact ⟨max 0 (z+d+x+a-min a (t-x)-t),min a (t-x),by omega⟩

/-- The relevant integer inputs of the external finite-set reduction.
The fourth-edge queries retain exactly the same capacities for 448 and 2047. -/
structure Inputs (k t x y z : Int) : Prop where
  big : k ≥ 3
  near : 6*t ≥ 5*k+2 ∨ (k=7 ∧ t=6) ∨ (k=13 ∧ t=11)
  limit : t ≤ k
  xy : x ≥ y
  yz : y ≥ z
  nz : z ≥ 0
  lex : 2*x+y ≤ 2*k-t+1
  middle : 2*y ≥ 2*t-k ∨ 3*x ≥ 4*t-2*k+1
  primary : ¬ Fits449 k t x y z
  ordinary : 2*x > k → x+y+z ≤ t → ∃ a b d : Int,
    0 ≤ a ∧ a ≤ k+x-t ∧ 2*x+b ≤ 2*k-t+1 ∧ 2*x+d ≤ 2*k-t+1 ∧
    ¬ Fits882 t x y z a b d
  targeted : x ≥ 1 → t+ x ≥ k+z+1 → 2*k+1 ≥ t+x+y → ∃ h a b : Int,
    0 ≤ h ∧ h < x ∧ x ≤ a ∧ a ≤ 2*k+1-t-x-y ∧ 0 ≤ b ∧ h+a+b ≤ k ∧
    (h+b ≥ x ∨ 2*x+h+b ≤ 2*k-t+1) ∧
    ¬ Fits449 k t a y h ∧ ¬ Fits2047 k t x y z h a b ∧ ¬ Fits448 k t x y z h a b

variable {k t x y z : Int}

theorem cap (H : Inputs k t x y z) : x < 3*t-2*k+y := by
  have := H.big
  have hn := H.near
  have hl := H.lex
  have hy := H.yz
  have hz := H.nz
  apply Classical.byContradiction
  intro he
  obtain ⟨a,b,d,ha,ha1,hb,hd,N⟩ := H.ordinary (by omega) (by omega)
  apply N
  apply fit882 <;> omega

theorem lowerY (H : Inputs k t x y z) : 2*y ≥ 2*t-k := by
  have a0 := H.big
  have hn := H.near
  have hl := H.lex
  have hy := H.yz
  have hz := H.nz
  have hp := H.middle
  have ht := H.limit
  have cx := cap H
  apply Classical.byContradiction
  intro he
  have hi : 3*x ≥ 4*t-2*k+1 := by omega
  obtain ⟨h,a,b,h0,h1,a0',a1,b0,all,gap,_,N,_⟩ := H.targeted (by omega) (by omega) (by omega)
  have el : h+k+b+2*x ≤ 3*t := by omega
  clear gap
  apply N
  apply fit2047 <;> omega

theorem constraints (H : Inputs k t x y z) :
    z ≤ x+y-3*t+2*k-1 ∧
    (z ≥ x-k+t ∨ z ≥ 5*t-4*k+x-y+1) := by
  have hk := H.big
  have hn := H.near
  have hl := H.lex
  have hx := H.xy
  have hy := H.yz
  have hz := H.nz
  have lo := lowerY H
  have up : z ≤ x+y-3*t+2*k-1 := by
    apply Classical.byContradiction
    intro he
    apply H.primary
    apply fit449 <;> omega
  refine ⟨up, ?_⟩
  by_cases hz0 : z ≥ x-k+t
  · exact .inl hz0
  right
  obtain ⟨h,a,b,h0,h1,a0,a1,b0,all,_,N,_,M⟩ := H.targeted (by omega) (by omega) (by omega)
  have hsmall : h ≤ 4*k-4*t-x := by
    apply Classical.byContradiction
    intro he
    by_cases yh : y ≥ h
    · apply N
      apply fit449 <;> omega
    have fp : Fits449 k t a h y := by
      apply fit449 <;> omega
    exact N (mirror449 fp)
  apply Classical.byContradiction
  intro he
  apply M
  apply fit448 <;> omega

theorem profile (H : Inputs k t x y z) :
    let D := 11*k-13*t
    2 ≤ D ∧ 5*k-4*D+13 ≤ 13*y ∧ 13*y ≤ 13*x ∧ 26*x ≤ 10*k+5*D ∧
    39*y ≤ 15*k+D+13 ∧ 3*k-5*D+13 ≤ 13*z ∧ 39*z ≤ 9*k+11*D-13 := by
  have hx := H.xy
  have hl := H.lex
  obtain ⟨up, lo⟩ := constraints H
  dsimp
  omega

theorem stability (H : Inputs k t x y z) :
    let D := 11*k-13*t
    (-5*D) ≤ 13*x-5*k ∧ 13*x-5*k ≤ 5*D ∧
    (-5*D) ≤ 13*y-5*k ∧ 13*y-5*k ≤ 5*D ∧
    (-5*D) ≤ 13*z-3*k ∧ 13*z-3*k ≤ 5*D := by
  have h := profile H
  dsimp at h ⊢
  omega

#print axioms profile
#print axioms stability
end Stability

-- ===== Early.lean =====
/- Keven Crick · kevencrick@icloud.com -/
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]

def Early (H : List (List α)) (x y : Nat) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, Miss (cap A B) C →
    ((cap A B).length ≤ y ∨ (cap A B).length < x) →
    (cap A C).length < x → x ≤ (cap B C).length
end Hyper.Pack7

-- ===== Earliest.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Extremal good triples and the missing-pair restriction. -/
set_option maxHeartbeats 3000000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {k t x y : Nat}

private def Realized (H : List (List α)) (x y : Nat) : Prop :=
  ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Miss (cap U V) W ∧
     x = (cap V W).length ∧ y = (cap U W).length ∧
     y ≤ x ∧ (cap U V).length ≤ y

private theorem orderThree (uni : Uniform H k)
    {A B C : List α} (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) (g : Miss (cap A B) C) :
    ∃ x y, Realized H x y ∧
      x ≤ max (cap A B).length (max (cap A C).length (cap B C).length) ∧
      y ≤ max (cap A C).length (cap B C).length := by
  have p := inclen (uni A a).1 (uni B b).1
  have q := inclen (uni A a).1 (uni C c).1
  have r := inclen (uni B b).1 (uni C c).1
  have u := turn g
  have v := turn u
  by_cases h1 : (cap A B).length ≤ (cap A C).length
  · by_cases h2 : (cap A C).length ≤ (cap B C).length
    · exact ⟨_,_,⟨_,a,_,b,_,c,g,rfl,rfl,by omega,by omega⟩,by omega⟩
    by_cases h3 : (cap A B).length ≤ (cap B C).length
    · exact ⟨_,_,⟨_,b,_,a,_,c,swap g,rfl,rfl,by omega,by omega⟩,by omega⟩
    exact ⟨_,_,⟨_,b,_,c,_,a,v,rfl,rfl,by omega,by omega⟩,by omega⟩
  by_cases h2 : (cap A B).length ≤ (cap B C).length
  · exact ⟨_,_,⟨_,a,_,c,_,b,swap u,rfl,rfl,by omega,by omega⟩,by omega⟩
  by_cases h3 : (cap A C).length ≤ (cap B C).length
  · exact ⟨_,_,⟨_,c,_,a,_,b,u,rfl,rfl,by omega,by omega⟩,by omega⟩
  exact ⟨_,_,⟨_,c,_,b,_,a,swap v,rfl,rfl,by omega,by omega⟩,by omega⟩

theorem earliest (uni : Uniform H k) (av : Avoid H t) (near : k ≤ 2*t) (lim : t ≤ k) :
    ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Miss (cap U V) W ∧
      (cap U W).length ≤ (cap V W).length ∧ (cap U V).length ≤ (cap U W).length ∧
      Early H (cap V W).length (cap U W).length := by
  obtain ⟨A,ha,_⟩ := av [] (by simp)
  obtain ⟨du,lu⟩ := uni A ha
  obtain ⟨B,hb,m⟩ := av (A.take t) (by simp; omega)
  have b := boundTrace du (by omega) m
  obtain ⟨C,hc,g⟩ := av (cap A B) (by omega)
  obtain ⟨a0,b0,r0,_⟩ := orderThree uni ha hb hc g
  obtain ⟨x,⟨y0,r1⟩,lx⟩ := minNat (P:=fun i => ∃ j, Realized H i j) a0 ⟨b0,r0⟩
  obtain ⟨y,⟨U,hu,V,hv,W,hw,ok,ex,ey,xy,yz⟩,ly⟩ := minNat (P:=Realized H x) y0 r1
  refine ⟨U,hu,V,hv,W,hw,ok,by omega,by omega,?_⟩
  intro I hi J hj L hl g' e1 e2
  obtain ⟨s,r,mem,p,q⟩ := orderThree uni hi hj hl g'
  have le := lx s ⟨r,mem⟩
  by_cases h : x = s
  · have := ly r (h.symm ▸ mem)
    omega
  omega

theorem pairBarrier (uni : Uniform H k) (av : Avoid H t) (best : Early H x y)
    (pos : 0 < x) {A B : List α} (ha : A ∈ H) (hb : B ∈ H)
    (small : (cap A B).length ≤ t)
    (ok : (cap A B).length ≤ y ∨ (cap A B).length < x) :
    2*x+(cap A B).length+t ≤ 2*k+1 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨da,la⟩ := uni A ha
  obtain ⟨db,lb⟩ := uni B hb
  let n := k+1-(x+(cap A B).length)
  have s := sizes A B
  have w := sizes B A
  have p := inclen da db
  obtain ⟨C,hc,m⟩ := av (cap A B ++ (diff A B).take n ++ (diff B A).take n)
    (by simp only [List.length_append,List.length_take]; unfold n; omega)
  have g : Miss (cap A B) C := fun i hi => m i (by simp [hi])
  have e : Miss ((diff A B).take n) C := fun i hi => m i (by simp [hi])
  have f : Miss ((diff B A).take n) C := fun i hi => m i (by simp [hi])
  have u := boundTrace (A:=diff A B) (List.filter_sublist.nodup da) (by unfold n; omega) e
  have v := boundTrace (A:=diff B A) (List.filter_sublist.nodup db) (by unfold n; omega) f
  rw [eraseFirst g] at u
  rw [eraseFirst (swap g)] at v
  have y1 : (cap A C).length < x := by unfold n at u; omega
  have y2 := best A ha B hb C hc g ok y1
  unfold n at v
  omega

theorem tripleSizes {U V W : List α} (du : U.Nodup) (dv : V.Nodup) (dw : W.Nodup)
    (g : Miss (cap U V) W) :
    (one U V W).length + (cap U V).length + (cap U W).length = U.length ∧
    (one V U W).length + (cap U V).length + (cap V W).length = V.length ∧
    (one W U V).length + (cap U W).length + (cap V W).length = W.length := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := trilen U V W du dv dw
  have t : (three U V W).length = 0 := by
    apply Classical.byContradiction; intro h
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (show three U V W ≠ [] by intro he; simp [he] at h)
    exact g i (inc.mp hi).1 (inc.mp hi).2
  omega
end Hyper.Pack7

-- ===== Sizes10.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Trace identities for the two fourth-edge queries. -/
set_option maxHeartbeats 3000000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {k t x y : Nat} {U V W E : List α}

theorem oneTrace (mx : Miss (cap U V) E) (mz : Miss (cap U W) E) :
    (cap (one U V W) E).length = (cap U E).length := by
  unfold one
  rw [eraseFirst (show Miss (cap (diff U V) W) E from
     fun i hi => mz i (inc.mpr ⟨(indf.mp (inc.mp hi).1).1,(inc.mp hi).2⟩)),eraseFirst mx]

theorem privateTrace (dv : V.Nodup) (good : Miss (cap U V) W)
    (mz : Miss (cap U V) E) :
    (cap (two V W U) E).length + (cap (one V U W) E).length = (cap V E).length := by
  have h := sizes (cap V E) W
  have f : (cap (two V W U) E).length = (cap (cap V E) W).length := by
    apply cardtrans (A:=cap (two V W U) E) (B:=cap (cap V E) W) (List.filter_sublist.nodup (two_nd _ dv))
      (List.filter_sublist.nodup (List.filter_sublist.nodup dv))
    intro i
    have k := good i
    simp only [inc,ltwo] at *
    grind
  have g : (cap (one V U W) E).length = (diff (cap V E) W).length := by
    apply cardtrans (A:=cap (one V U W) E) (B:=diff (cap V E) W) (List.filter_sublist.nodup (one_nd _ dv))
      (List.filter_sublist.nodup (List.filter_sublist.nodup dv))
    intro i
    have k := mz i
    simp only [inc,lone,indf] at *
    grind
  omega

theorem ownTrace (dv : V.Nodup) (dw : W.Nodup)
    (good : Miss (cap U V) W) (mx : Miss (cap U W) E) (md : Miss (one W U V) E) :
    (cap (two V W U) E).length = (cap W E).length := by
  apply cardtrans (A:=cap (two V W U) E) (B:=cap W E) (List.filter_sublist.nodup (two_nd _ dv)) (List.filter_sublist.nodup dw)
  intro i
  have a := good i
  have b := mx i
  have c := md i
  simp only [inc,ltwo,lone] at *
  grind

theorem queryBarrier (uni : Uniform H k) (av : Avoid H t) (best : Early H x y)
    (pos : 0 < x) (le : x ≤ t) {A B : List α} (ha : A ∈ H) (hb : B ∈ H) :
    x ≤ (cap A B).length ∨ 2*x+(cap A B).length+t ≤ 2*k+1 := by
  by_cases h : x ≤ (cap A B).length
  · exact .inl h
  exact .inr (pairBarrier uni av best pos ha hb (by omega) (.inr (by omega)))
end Hyper.Pack7

-- ===== NoFits.lean =====
/-
Erdős 644 I. Unrestricted finite-list obstructions for the four stability tests.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {k t : Nat} {U V W E : List α}

omit [DecidableEq α] in
private theorem splitAtCost (L : List α) (j : Int) (h : 0 ≤ j) (g : j ≤ L.length) :
    ∃ R S : List α, (R.length : Int) = j ∧ (S.length : Int) = L.length - j ∧
        ∀ p ∈ L, p ∈ R ∨ p ∈ S := by
  refine ⟨L.take j.toNat, L.drop j.toNat, ?_, ?_, ?_⟩
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega
  · intro p hp
    apply List.mem_append.mp
    rwa [List.take_append_drop]

omit [DecidableEq α] in
private theorem lastFour (loc : Local H 7) (av : Avoid H t)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (J K L M : List α)
    (hj : J.length ≤ t) (hk : K.length ≤ t) (hl : L.length ≤ t) (hm : M.length ≤ t)
    (cov : ∀ p q, (p ∈ U ∨ q ∈ U) → (p ∈ V ∨ q ∈ V) → (p ∈ W ∨ q ∈ W) →
      (p ∈ J ∧ q ∈ J) ∨ (p ∈ K ∧ q ∈ K) ∨ (p ∈ L ∧ q ∈ L) ∨ (p ∈ M ∧ q ∈ M)) : False := by
  obtain ⟨A,ha,ma⟩ := av J hj
  obtain ⟨B,hb,mb⟩ := av K hk
  obtain ⟨C,hc,mc⟩ := av L hl
  obtain ⟨D,hd,md⟩ := av M hm
  obtain ⟨p,q,hit⟩ := loc [U,V,W,A,B,C,D] (by simp [hu,hv,hw,ha,hb,hc,hd]) (by simp) (by simp)
  have c := cov p q (hit U (by simp)) (hit V (by simp)) (hit W (by simp))
  have a := hit A (by simp)
  have b := hit B (by simp)
  have e := hit C (by simp)
  have f := hit D (by simp)
  unfold Miss at *
  grind

private theorem lastThree (loc : Local H 7) (av : Avoid H t)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (_good : Miss (cap U V) W)
    (he : E ∈ H) (mx : Miss (cap U W) E) (mz : Miss (cap U V) E)
    (J K L : List α) (hj : J.length ≤ t) (hk : K.length ≤ t) (hl : L.length ≤ t)
    (cov : ∀ p q, Pairing U V W E p q → Join J K L p q) : False := by
  obtain ⟨A,ha,ma⟩ := av J hj
  obtain ⟨B,hb,mb⟩ := av K hk
  obtain ⟨C,hc,mc⟩ := av L hl
  obtain ⟨p,q,hit⟩ := loc [U,V,W,E,A,B,C] (by simp [hu,hv,hw,he,ha,hb,hc]) (by simp) (by simp)
  have o : Miss (three U V W) E := by
    intro u h
    exact mz u (inc.mpr ⟨(lthree.mp h).1,(lthree.mp h).2.1⟩)
  have f : Miss (two U W V) E := fun u h => mx u (inc.mpr ⟨(ltwo.mp h).1,(ltwo.mp h).2.1⟩)
  have g : Miss (two U V W) E := fun u h => mz u (inc.mpr ⟨(ltwo.mp h).1,(ltwo.mp h).2.1⟩)
  have c := pairs U V W E o f g p q (hit U (by simp)) (hit V (by simp)) (hit W (by simp)) (hit E (by simp))
  have w : Join J K L p q := c.elim (cov p q) (fun z => (cov q p z).flip)
  have a := hit A (by simp)
  have b := hit B (by simp)
  have e := hit C (by simp)
  clear c
  unfold Miss at ma mb mc
  unfold Join at w
  grind

private theorem tricap (un : Uniform H k)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (good : Miss (cap U V) W) :
    (two V W U).length = (cap V W).length ∧
    (two U W V).length = (cap U W).length ∧
    (two U V W).length = (cap U V).length ∧
    (one U V W).length + (cap U W).length + (cap U V).length = k ∧
    (one V U W).length + (cap V W).length + (cap U V).length = k ∧
    (one W U V).length + (cap V W).length + (cap U W).length = k := by
  obtain ⟨du,ul⟩ := un U hu
  obtain ⟨dv,vl⟩ := un V hv
  obtain ⟨dw,wl⟩ := un W hw
  have he : three U V W = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p h
    obtain ⟨a,b,c⟩ := lthree.mp h
    exact good p (inc.mpr ⟨a,b⟩) c
  have := trilen U V W du dv dw
  rw [he, List.length_nil] at this
  omega

theorem no449 (un : Uniform H k) (loc : Local H 7) (av : Avoid H t)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (good : Miss (cap U V) W) :
    ¬ Stability.Fits449 k t (cap V W).length (cap U W).length (cap U V).length := by
  rintro ⟨i,j,l,hi,hi',hj,hj',hl,hl',h0,h1,h2,h3⟩
  obtain ⟨p,p',lp,lp',sp⟩ := splitAtCost (cap V W) i hi hi'
  obtain ⟨q,q',lq,lq',sq⟩ := splitAtCost (cap U W) j hj hj'
  obtain ⟨r,r',lr,lr',sr⟩ := splitAtCost (cap U V) l hl hl'
  have h := tricap un hu hv hw good
  apply lastFour loc av hu hv hw
    (cap V W ++ q' ++ r' ++ one U V W)
    (p ++ q ++ r)
    (p' ++ cap U W ++ r' ++ one V U W)
    (p' ++ q' ++ cap U V ++ one W U V)
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  intro a b ha hb hc
  have a0 := good a
  have b0 := good b
  have a1 := sp a
  have a2 := sq a
  have a3 := sr a
  have b1 := sp b
  have b2 := sq b
  have b3 := sr b
  simp only [List.mem_append,inc,lone] at a0 b0 a1 a2 a3 b1 b2 b3 ⊢
  grind
#print axioms no449

theorem no882 (un : Uniform H k) (loc : Local H 7) (av : Avoid H t)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (good : Miss (cap U V) W)
    (he : E ∈ H) (mx : Miss (cap U W) E) (mz : Miss (cap U V) E)
    (my : Miss (cap V W) E) :
    ¬ Stability.Fits882 t (cap V W).length (cap U W).length (cap U V).length
      (cap (one U V W) E).length (cap (one V U W) E).length (cap (one W U V) E).length := by
  rintro ⟨i,j,hi,hi',hj,hj',h1,h2,h4⟩
  have tr := tricap un hu hv hw good
  obtain ⟨p,p',lp,lp',sp⟩ := splitAtCost (two V W U) i hi (by omega)
  obtain ⟨q,q',lq,lq',sq⟩ := splitAtCost (cap (one U V W) E) j hj hj'
  apply lastThree loc av hu hv hw good he mx mz
    (two V W U ++ q)
    (p ++ two U W V ++ q' ++ cap (one V U W) E)
    (p' ++ two U V W ++ q' ++ cap (one W U V) E)
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  intro a b pair
  have a0 := good a
  have a1 := my a
  have a2 := sp a
  have b1 := sq b
  simp only [Pairing,Join,List.mem_append,lthree,ltwo,lone,inc] at a0 a1 a2 b1 pair ⊢
  grind

theorem no448 (un : Uniform H k) (loc : Local H 7) (av : Avoid H t)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (good : Miss (cap U V) W)
    (he : E ∈ H) (mx : Miss (cap U W) E) (mz : Miss (cap U V) E)
    (md : Miss (one W U V) E) :
    ¬ Stability.Fits448 k t (cap V W).length (cap U W).length (cap U V).length
      (cap (two V W U) E).length (cap (one U V W) E).length (cap (one V U W) E).length := by
  rintro ⟨i,j,hi,hi',hj,hj',h1,h2,h4⟩
  have tr := tricap un hu hv hw good
  have sa := sizes (one U V W) E
  obtain ⟨p,p',lp,lp',sp⟩ := splitAtCost (cap (one V U W) E) i hi hi'
  obtain ⟨q,q',lq,lq',sq⟩ := splitAtCost (diff (one U V W) E) j hj (by omega)
  apply lastThree loc av hu hv hw good he mx mz
    (cap (two V W U) E ++ two U W V ++ two U V W ++ p ++ q)
    (two V W U ++ cap (one U V W) E ++ q')
    (two U W V ++ p')
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  intro a b pair
  have a0 := good a
  have b0 := md b
  have b1 := sp b
  have b2 := sq b
  simp only [Pairing,Join,List.mem_append,lthree,ltwo,lone,inc,indf] at a0 b0 b1 b2 pair ⊢
  grind

theorem no2047 (un : Uniform H k) (loc : Local H 7) (av : Avoid H t)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (good : Miss (cap U V) W)
    (he : E ∈ H) (mx : Miss (cap U W) E) (mz : Miss (cap U V) E)
    (md : Miss (one W U V) E) :
    ¬ Stability.Fits2047 k t (cap V W).length (cap U W).length (cap U V).length
      (cap (two V W U) E).length (cap (one U V W) E).length (cap (one V U W) E).length := by
  rintro ⟨i,j,u,v,w,hi,hi',hj,hj',up,vp,wp,tot,h1,h2,h4⟩
  have tr := tricap un hu hv hw good
  have sa := sizes (one U V W) E
  obtain ⟨p,p',lp,lp',sp⟩ := splitAtCost (two U V W) i hi (by omega)
  obtain ⟨q,q',lq,lq',sq⟩ := splitAtCost (cap (one U V W) E) j hj hj'
  obtain ⟨r,R,lr,lR,sr⟩ := splitAtCost (diff (one U V W) E) u up (by omega)
  obtain ⟨f,f',lf,lf',sf⟩ := splitAtCost R v vp (by omega)
  apply lastThree loc av hu hv hw good he mx mz
    (cap (two V W U) E ++ two U W V ++ cap (one V U W) E ++ p ++ r)
    (two V W U ++ p' ++ q ++ f)
    (two V W U ++ q' ++ f')
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  intro a b pair
  have a0 := good a
  have b0 := md b
  have b1 := sp b
  have b2 := sq b
  have b3 := sr b
  have b4 := sf b
  simp only [Pairing,Join,List.mem_append,lthree,ltwo,lone,inc,indf] at a0 b0 b1 b2 b3 pair ⊢
  grind
#print axioms no882
#print axioms no448
#print axioms no2047
end Hyper.Pack7

-- ===== Ordinary.lean =====
/-
Erdős 644 I. The ordinary query on an extremal triple.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 3000000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {k t : Nat} {U V W : List α}

theorem ordinary (un : Uniform H k) (loc : Local H 7) (av : Avoid H t)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (good : Miss (cap U V) W)
    (best : Early H (cap V W).length (cap U W).length)
    (le : (cap V W).length ≤ t) (lim : t ≤ k) :
    2*((cap V W).length : Int) > k →
    ((cap V W).length : Int)+(cap U W).length+(cap U V).length ≤ t →
    ∃ a b d : Int, 0 ≤ a ∧ a ≤ (k : Int)+(cap V W).length-t ∧
      2*((cap V W).length : Int)+b ≤ 2*(k : Int)-t+1 ∧
      2*((cap V W).length : Int)+d ≤ 2*(k : Int)-t+1 ∧
      ¬ Stability.Fits882 t (cap V W).length (cap U W).length (cap U V).length a b d := by
  intro heavy light
  obtain ⟨du,lu⟩ := un U hu
  obtain ⟨dv,lv⟩ := un V hv
  obtain ⟨dw,lw⟩ := un W hw
  have sz := tripleSizes du dv dw good
  let n := t - ((cap V W).length+(cap U W).length+(cap U V).length)
  have fit : n ≤ (one U V W).length := by unfold n; omega
  obtain ⟨E,he,m⟩ := av (cap V W ++ cap U W ++ cap U V ++ (one U V W).take n)
    (by simp only [List.length_append,List.length_take]; unfold n; omega)
  have my : Miss (cap V W) E := fun p h => m p (by simp [h])
  have mx : Miss (cap U W) E := fun p h => m p (by simp [h])
  have mz : Miss (cap U V) E := fun p h => m p (by simp [h])
  have mc : Miss ((one U V W).take n) E := fun p h => m p (by simp [h])
  have c := boundTrace (one_nd W du) fit mc
  have ps : 0 < (cap V W).length := by omega
  have b := queryBarrier un av best ps le hv he
  have d := queryBarrier un av best ps le hw he
  have b0 := sizes (one V U W) E
  have d0 := sizes (one W U V) E
  have b1 := oneTrace (swap mz) my
  have d1 := oneTrace (swap mx) (swap my)
  refine ⟨_,_,_,?_,?_,?_,?_,no882 un loc av hu hv hw good he mx mz my⟩
  all_goals unfold n at c; omega

#print axioms ordinary
end Hyper.Pack7

-- ===== Targeted.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] The targeted fourth edge, with integral capacities. -/
set_option maxHeartbeats 5000000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {k t : Nat} {U V W : List α}

theorem targeted (un : Uniform H k) (loc : Local H 7) (av : Avoid H t)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (good : Miss (cap U V) W)
    (best : Early H (cap V W).length (cap U W).length)
    (le : (cap V W).length ≤ t) :
    let x := ((cap V W).length : Int)
    let y := ((cap U W).length : Int)
    let z := ((cap U V).length : Int)
    x ≥ 1 → t + x ≥ k+z+1 → 2*(k:Int)+1 ≥ t+x+y → ∃ h a b : Int,
    0 ≤ h ∧ h < x ∧ x ≤ a ∧ a ≤ 2*(k:Int)+1-t-x-y ∧ 0 ≤ b ∧ h+a+b ≤ k ∧
    (h+b ≥ x ∨ 2*x+h+b ≤ 2*(k:Int)-t+1) ∧
    ¬ Stability.Fits449 k t a y h ∧ ¬ Stability.Fits2047 k t x y z h a b ∧
    ¬ Stability.Fits448 k t x y z h a b := by
  dsimp
  intro pos elig avail
  obtain ⟨du,lu⟩ := un U hu
  obtain ⟨dv,lv⟩ := un V hv
  obtain ⟨dw,lw⟩ := un W hw
  obtain ⟨u,_,w⟩ := tripleSizes du dv dw good
  let r := t + (cap V W).length - (k+(cap U V).length+1)
  let Q := (cap U V) ++ (cap U W) ++ (one W U V) ++ (cap V W).take 1 ++ (one U V W).take r
  obtain ⟨E,he,m⟩ := av Q (by
    simp only [Q,List.length_append,List.length_take]
    unfold r; omega)
  have mx : Miss (cap U W) E := fun i hi => m i (by simp [Q,hi])
  have mz : Miss (cap U V) E := fun i hi => m i (by simp [Q,hi])
  have md : Miss (one W U V) E := fun i hi => m i (by simp [Q,hi])
  have m1 : Miss ((cap V W).take 1) E := fun i hi => m i (by simp [Q,hi])
  have ma : Miss ((one U V W).take r) E := fun i hi => m i (by simp [Q,hi])
  have ac := boundTrace (A:=one U V W) (one_nd _ du) (by unfold r; omega) ma
  have hh := boundTrace (A:=cap V W) (List.filter_sublist.nodup dv) (by omega) m1
  have heq := privateTrace dv good mz
  have aeq := oneTrace mz mx
  have weq := ownTrace dv dw good mx md
  have z0 := queryBarrier un av best (by omega) le hv he
  have hle : (cap (two V W U) E).length ≤ (cap (cap V W) E).length := by
    apply List.Nodup.length_le_of_subset
    · exact List.filter_sublist.nodup (two_nd U dv)
    intro i hi
    simp only [inc,ltwo] at hi ⊢
    exact ⟨⟨hi.1.1,hi.1.2.1⟩,hi.2⟩
  have eq := inclen dw du
  have alo := best W hw U hu E he (swap mx) (.inl (by omega)) (by omega)
  have gn : Miss (cap W E) U := turn (turn mx)
  have N := no449 un loc av hw he hu gn
  have eq2 := inclen (un E he).1 du
  rw [eq2,eq,←aeq,←weq] at N
  have n := no2047 un loc av hu hv hw good he mx mz md
  have l := no448 un loc av hu hv hw good he mx mz md
  obtain ⟨F,f,_⟩ := traces E U V W (un E he).1 du dv dw
    (fun i hi => mz i (inc.mp hi).1)
    (fun i hi => mx i (indf.mp hi).1) (fun i hi => mz i (indf.mp hi).1)
  rw [(un E he).2] at f
  refine ⟨(cap (two V W U) E).length, (cap (one U V W) E).length,
    (cap (one V U W) E).length, ?_, ?_, ?_, ?_, ?_, ?_, ?_, N, n, l⟩ <;>
    unfold r at ac <;> omega

#print axioms targeted
end Hyper.Pack7

-- ===== Reduction.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Deriving the full arithmetic model from actual lists. -/
set_option maxHeartbeats 5000000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]

theorem reduction {H : List (List α)} {k t : Nat}
    (uni : Uniform H k) (loc : LocalSets H 7) (bad : ¬ TauLE H t) (hk : k ≥ 3)
    (near : 6*t ≥ 5*k+2 ∨ (k=7 ∧ t=6) ∨ (k=13 ∧ t=11)) (lim : t ≤ k) :
    ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Miss (cap U V) W ∧
      Early H (cap V W).length (cap U W).length ∧
      Stability.Inputs k t (cap V W).length (cap U W).length (cap U V).length := by
  have av := avoid_of_not (fun z : Bound H t => bad (liftBound z))
  obtain ⟨U,hu,V,hv,W,hw,good,xy,yz,best⟩ := earliest uni av (by omega) lim
  have mid := middle uni loc hu hv hw good xy yz
  have m :
      2*((cap U W).length : Int) ≥ 2*(t:Int)-k ∨
      3*((cap V W).length : Int) ≥ 4*(t:Int)-2*k+1 := by
    apply Classical.byContradiction
    intro h
    apply bad
    obtain ⟨S,d,l,hit⟩ := mid
    exact ⟨S,d,by omega,hit⟩
  have pos : 0 < (cap V W).length := by omega
  have g := (tripleSizes (uni U hu).1 (uni V hv).1 (uni W hw).1 good).2.2
  rw [(uni W hw).2] at g
  have lex := pairBarrier uni av best pos hu hw (by omega) (.inl (by omega))
  have le : (cap V W).length ≤ t := by omega
  have local7 := liftLocal loc
  refine ⟨U,hu,V,hv,W,hw,good,best,?_⟩
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,m,
    no449 uni local7 av hu hv hw good,
    ordinary uni local7 av hu hv hw good best le lim,
    targeted uni local7 av hu hv hw good best le⟩

#print axioms reduction
end Hyper.Pack7

-- ===== Five.lean =====
/-
Erdős 644 I. Five anchors and two final blocks.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 2000000
namespace Five
variable {α : Type}

structure Cells (α : Type) where
  X : α → Prop
  Y : α → Prop
  Z : α → Prop
  D : α → Prop
  U : α → Prop
  V : α → Prop
  F : α → Prop
  G : α → Prop

variable (s : Cells α)
def B (p : α) := s.X p ∨ s.Y p ∨ s.D p
def C (p : α) := s.X p ∨ s.Z p ∨ s.U p
def E (p : α) := s.Y p ∨ s.Z p ∨ s.V p

def Valid (p : α) : Prop :=
  ¬(B s p ∧ C s p ∧ E s p) ∧
  (B s p → C s p → s.X p) ∧ (B s p → E s p → s.Y p) ∧ (C s p → E s p → s.Z p) ∧
  (s.X p → ¬s.F p ∧ ¬s.G p) ∧
  ((s.Y p ∨ s.Z p ∨ s.D p) → ¬(s.F p ∧ s.G p))

def Hit (p q : α) : Prop :=
  (B s p ∨ B s q) ∧ (C s p ∨ C s q) ∧ (E s p ∨ E s q) ∧
  (s.F p ∨ s.F q) ∧ (s.G p ∨ s.G q)

def active (p : α) : Prop := s.F p ∨ s.G p
def both (p : α) : Prop := s.F p ∧ s.G p
def cross (p q : α) : Prop :=
  (s.F p ∧ s.G q) ∨ (s.G p ∧ s.F q)

def Candidate (p q : α) : Prop :=
  (s.X p ∧ s.V q ∧ both s q) ∨
  (s.Y p ∧ s.U q ∧ (cross s p q ∨ both s q)) ∨
  (s.Y p ∧ s.Z q ∧ cross s p q) ∨
  (s.D p ∧ s.Z q ∧ cross s p q)

theorem masks {p q : α} (hp : Valid s p) (hq : Valid s q) :
    Hit s p q ↔ Candidate s p q ∨ Candidate s q p := by
  unfold Hit Candidate both cross
  unfold Valid at hp hq
  unfold B C E at *
  grind

def Left (D1 : α → Prop) (p : α) : Prop :=
  s.X p ∨ (s.V p ∧ both s p) ∨ (s.Z p ∧ active s p) ∨ D1 p

def Right (D2 : α → Prop) (p : α) : Prop :=
  s.Y p ∨ (s.U p ∧ active s p) ∨ (s.Z p ∧ active s p) ∨ D2 p

theorem blocks {D1 D2 : α → Prop}
    (split : ∀ p, s.D p → active s p → D1 p ∨ D2 p)
    {p q : α} (hp : Valid s p) (hq : Valid s q) (hit : Hit s p q) :
    (Left s D1 p ∧ Left s D1 q) ∨ (Right s D2 p ∧ Right s D2 q) := by
  have c := (masks s hp hq).mp hit
  have u := split p
  have v := split q
  clear split hit hp hq
  unfold Left Right
  unfold Candidate at c
  unfold active at *
  unfold both cross at *
  grind

def Thin (D1 : α → Prop) (p : α) : Prop :=
  s.X p ∨ (s.V p ∧ both s p) ∨ (s.Z p ∧ s.G p) ∨ D1 p

theorem sharp {D1 D2 : α → Prop}
    (miss : ∀ p, s.D p → ¬s.G p)
    (split : ∀ p, s.D p → s.F p → D1 p ∨ D2 p)
    {p q : α} (hp : Valid s p) (hq : Valid s q) (hit : Hit s p q) :
    (Thin s D1 p ∧ Thin s D1 q) ∨ (Right s D2 p ∧ Right s D2 q) := by
  have c := (masks s hp hq).mp hit
  have u := split p
  have v := split q
  have r := miss p
  have t := miss q
  clear split hit hp hq miss
  unfold Thin Right active
  unfold Candidate at c
  unfold both cross at *
  grind

theorem seven {D1 D2 H J : α → Prop}
    (miss : ∀ p, s.D p → ¬s.G p)
    (split : ∀ p, s.D p → s.F p → D1 p ∨ D2 p)
    (h : ∀ p, Thin s D1 p → ¬H p)
    (j : ∀ p, Right s D2 p → ¬J p)
    (valid : ∀ p, Valid s p) :
    ¬ ∃ p q, Hit s p q ∧ (H p ∨ H q) ∧ (J p ∨ J q) := by
  rintro ⟨p,q,h1,h2,h3⟩
  rcases sharp s miss split (valid p) (valid q) h1 with ⟨a,b⟩ | ⟨a,b⟩
  · exact h2.elim (h p a) (h q b)
  · exact h3.elim (j p a) (j q b)

/-- x,y are counts in X,Y. v counts the V-points in both F,G.
u counts all U-points used by F or G. zf,zg count the two disjoint
pieces of Z and d counts D∩F. The integer i is placed on the left. -/
theorem budget {x y v u zf zg d t : Int}
    (hn : 0 ≤ d)
    (l : x+v+zg ≤ t)
    (r : y+u+zf+zg ≤ t)
    (m : x+y+v+u+zf+2*zg+d ≤ 2*t) :
    ∃ i : Int, 0 ≤ i ∧ i ≤ d ∧ x+v+zg+i ≤ t ∧ y+u+zf+zg+(d-i) ≤ t := by
  exact ⟨min d (t-x-v-zg), by omega⟩

#print axioms masks
#print axioms blocks
#print axioms sharp
#print axioms seven
#print axioms budget
end Five

-- ===== Four.lean =====
/-
Erdős 644 I. Four-anchor cover 5815.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 2000000
namespace Four
open Five
variable {α : Type} (s : Cells α)

def Valid (p : α) : Prop :=
  ¬(B s p ∧ C s p ∧ E s p) ∧
  (B s p → C s p → s.X p) ∧ (B s p → E s p → s.Y p) ∧ (C s p → E s p → s.Z p) ∧
  (s.X p → ¬s.F p)

def Hit (p q : α) : Prop :=
  (B s p ∨ B s q) ∧ (C s p ∨ C s q) ∧ (E s p ∨ E s q) ∧
  (s.F p ∨ s.F q)

-- Split X between masks 3 and 5, split D\F across all three blocks.
structure Pieces (α : Type) where
  X3 : α → Prop
  X5 : α → Prop
  D1 : α → Prop
  D2 : α → Prop
  D4 : α → Prop

variable (a : Pieces α)

def Split (p : α) : Prop :=
  (s.X p → a.X3 p ∨ a.X5 p) ∧
  (s.D p → ¬s.F p → a.D1 p ∨ a.D2 p ∨ a.D4 p)

def One (p : α) : Prop :=
  s.X p ∨ (s.Z p ∧ s.F p) ∨ (s.V p ∧ s.F p) ∨ a.D1 p

def Two (p : α) : Prop :=
  a.X3 p ∨ (s.Y p ∧ s.F p) ∨ s.Z p ∨ (s.D p ∧ s.F p) ∨ a.D2 p

def Four (p : α) : Prop :=
  a.X5 p ∨ s.Y p ∨ (s.Z p ∧ s.F p) ∨ s.U p ∨ a.D4 p

theorem blocks {p q : α} (hp : Valid s p) (hq : Valid s q)
    (sp : Split s a p) (sq : Split s a q) (hit : Hit s p q) :
    (One s a p ∧ One s a q) ∨ (Two s a p ∧ Two s a q) ∨
    (Four s a p ∧ Four s a q) := by
  unfold One Two Four
  unfold Split at sp sq
  unfold Valid at hp hq
  unfold Hit at hit
  unfold B C E at *
  grind

theorem seven {H J K : α → Prop}
    (valid : ∀ p, Valid s p)
    (split : ∀ p, Split s a p)
    (h : ∀ p, One s a p → ¬H p)
    (j : ∀ p, Two s a p → ¬J p)
    (k : ∀ p, Four s a p → ¬K p) :
    ¬ ∃ p q, Hit s p q ∧ (H p ∨ H q) ∧ (J p ∨ J q) ∧ (K p ∨ K q) := by
  rintro ⟨p,q,h0,h1,h2,h3⟩
  rcases blocks s a (valid p) (valid q) (split p) (split q) h0 with
    ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
  · exact h1.elim (h p u) (h q v)
  · exact h2.elim (j p u) (j q v)
  · exact h3.elim (k p u) (k q v)

#print axioms blocks
#print axioms seven
end Four

-- ===== Extraction.lean =====
/-
Erdős 644 I. Small classes, finite splits and seven-set extraction.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 2000000
namespace Extraction
open Hyper
variable {α : Type}

def Small (P : α → Prop) (n : Int) : Prop :=
  ∃ L : List α, (L.length : Int) ≤ n ∧ ∀ p, P p → p ∈ L
def Member (H : List (List α)) (P : α → Prop) : Prop :=
  ∃ A ∈ H, ∀ p, P p ↔ p ∈ A

variable {P Q : α → Prop} {n m : Int}

theorem Small.nonneg (h : Small P n) : 0 ≤ n := by
  obtain ⟨L,u,_⟩ := h
  omega

theorem Small.empty (h : Small P 0) (p : α) : ¬P p := by
  obtain ⟨L,u,v⟩ := h
  have hl := List.length_eq_zero_iff.mp (show L.length = 0 by omega)
  intro hp
  have hx := v p hp
  simp [hl] at hx

theorem Small.add (h : Small P n) (g : Small Q m) : Small (fun p => P p ∨ Q p) (n+m) := by
  obtain ⟨L,u,v⟩ := h
  obtain ⟨M,r,s⟩ := g
  refine ⟨L++M, by rw [List.length_append]; omega, ?_⟩
  intro p hp
  exact List.mem_append.mpr (hp.imp (v p) (s p))

theorem Small.weaken (h : Small P n) (le : n ≤ m) : Small P m := by
  obtain ⟨L,u,v⟩ := h
  exact ⟨L,by omega,v⟩

theorem Small.restrict (h : Small P n) (imp : ∀ p, Q p → P p) : Small Q n := by
  obtain ⟨L,u,v⟩ := h
  exact ⟨L,u,fun p hp => v p (imp p hp)⟩

theorem Small.two {i j : Int} (h : Small P n) (hi : 0 ≤ i) (hj : 0 ≤ j) (hn : n ≤ i+j) :
    ∃ A B : α → Prop, Small A i ∧ Small B j ∧ (∀ p, P p → A p ∨ B p) := by
  obtain ⟨L,u,v⟩ := h
  refine ⟨fun p => p ∈ L.take i.toNat, fun p => p ∈ L.drop i.toNat,
    ⟨_,by rw [List.length_take]; omega, fun _ hp => hp⟩,
    ⟨_,by rw [List.length_drop]; omega, fun _ hp => hp⟩, ?_⟩
  intro p hp
  exact List.mem_append.mp (by rw [List.take_append_drop]; exact v p hp)

theorem Small.three {i j k : Int} (h : Small P n)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hn : n ≤ i+j+k) :
    ∃ A B C : α → Prop, Small A i ∧ Small B j ∧ Small C k ∧ (∀ p, P p → A p ∨ B p ∨ C p) := by
  obtain ⟨A,Y,ha,hy,s⟩ := h.two hi (show 0 ≤ j+k by omega) (by omega)
  obtain ⟨B,C,hb,hc,r⟩ := hy.two hj hk (by omega)
  exact ⟨A,B,C,ha,hb,hc,fun p hp => (s p hp).imp_right (r p)⟩

variable {H : List (List α)} {t : Nat}
theorem avoid [DecidableEq α] (neg : ¬TauLE H t) (h : Small P t) :
    ∃ Q : α → Prop, Member H Q ∧ ∀ p, P p → ¬Q p := by
  obtain ⟨L,u,v⟩ := h
  have av : Avoid H t := avoid_of_not (fun b => neg (liftBound b))
  obtain ⟨A,g,w⟩ := av L (by omega)
  exact ⟨fun p => p ∈ A, ⟨A,g, fun p => Iff.rfl⟩, fun p hp => w p (v p hp)⟩

theorem seven [DecidableEq α] {A B C D E F G : α → Prop} (loc : LocalSets H 7)
    (a : Member H A) (b : Member H B) (c : Member H C) (d : Member H D)
    (e : Member H E) (f : Member H F) (g : Member H G) :
    ∃ p q, (A p ∨ A q) ∧ (B p ∨ B q) ∧ (C p ∨ C q) ∧ (D p ∨ D q) ∧
      (E p ∨ E q) ∧ (F p ∨ F q) ∧ (G p ∨ G q) := by
  obtain ⟨L1,h1,w1⟩ := a
  obtain ⟨L2,h2,w2⟩ := b
  obtain ⟨L3,h3,w3⟩ := c
  obtain ⟨L4,h4,w4⟩ := d
  obtain ⟨L5,h5,w5⟩ := e
  obtain ⟨L6,h6,w6⟩ := f
  obtain ⟨L7,h7,w7⟩ := g
  let edges := [L1,L2,L3,L4,L5,L6,L7]
  have sub : ∀ L ∈ edges, L ∈ H := by
    intro L l
    simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨p,q,hit⟩ := liftLocal loc edges sub (by simp [edges]) (by simp [edges])
  exact ⟨p,q,
    (hit L1 (by simp [edges])).imp (w1 p).mpr (w1 q).mpr,
    (hit L2 (by simp [edges])).imp (w2 p).mpr (w2 q).mpr,
    (hit L3 (by simp [edges])).imp (w3 p).mpr (w3 q).mpr,
    (hit L4 (by simp [edges])).imp (w4 p).mpr (w4 q).mpr,
    (hit L5 (by simp [edges])).imp (w5 p).mpr (w5 q).mpr,
    (hit L6 (by simp [edges])).imp (w6 p).mpr (w6 q).mpr,
    (hit L7 (by simp [edges])).imp (w7 p).mpr (w7 q).mpr⟩

#print axioms Small.two
#print axioms Small.three
#print axioms avoid
#print axioms seven
end Extraction

-- ===== Packing10.lean =====
/-
Erdős 644 I. Conversion of four and five anchor capacities to a transversal.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 3000000
namespace Extraction
open Hyper Five
variable {α : Type} [DecidableEq α] {H : List (List α)} {t : Nat} {s : Cells α}

theorem four {x y z u o j b dn a : Int}
    (loc : LocalSets H 7) (B0 : Member H (B s)) (C0 : Member H (C s)) (E0 : Member H (E s))
    (F0 : Member H s.F) (valid : ∀ p, Four.Valid s p)
    (X : Small s.X x) (Y : Small s.Y y) (Z : Small s.Z z) (U : Small s.U u)
    (O : Small (fun p => s.V p ∧ s.F p) o) (J : Small (fun p => s.Z p ∧ s.F p) j)
    (B1 : Small (fun p => (s.Y p ∨ s.D p) ∧ s.F p) b)
    (N : Small (fun p => s.D p ∧ ¬s.F p) dn)
    (ha : 0 ≤ a) (hx : a ≤ x) (l1 : x+j+o ≤ t) (l2 : a+b+z ≤ t)
    (l4 : x-a+y+j+u ≤ t) (tot : (x+j+o)+(a+b+z)+(x-a+y+j+u)+dn ≤ 3*t) :
    TauLE H t := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨X3,X5,x3,x5,splitX⟩ := X.two ha (show 0 ≤ x-a by omega) (by omega)
  obtain ⟨D1,D2,D4,d1,d2,d4,splitD⟩ := N.three (show 0 ≤ (t:Int)-(x+j+o) by omega)
    (show 0 ≤ (t:Int)-(a+b+z) by omega) (show 0 ≤ (t:Int)-(x-a+y+j+u) by omega) (by omega)
  let pieces : Four.Pieces α := ⟨X3,X5,D1,D2,D4⟩
  have split : ∀ p, Four.Split s pieces p :=
    fun p => ⟨splitX p, fun d f => splitD p ⟨d,f⟩⟩
  have h1 : Small (Four.One s pieces) t :=
    (X.add (J.add (O.add d1))).weaken (by omega)
  have h2 : Small (Four.Two s pieces) t := by
    refine ((x3.add (B1.add (Z.add d2))).weaken (show a+(b+(z+_)) ≤ (t:Int) by omega)).restrict ?_
    intro p h
    unfold Four.Two at h
    dsimp [pieces] at *
    grind
  have h4 : Small (Four.Four s pieces) t :=
    (x5.add (Y.add (J.add (U.add d4)))).weaken (by omega)
  obtain ⟨L,l,missL⟩ := avoid neg h1
  obtain ⟨M,m,missM⟩ := avoid neg h2
  obtain ⟨N',n,missN⟩ := avoid neg h4
  obtain ⟨p,q,w1,w2,w3,w4,w5,w6,w7⟩ := seven loc B0 C0 E0 F0 l m n
  exact Four.seven s pieces valid split missL missM missN ⟨p,q,⟨w1,w2,w3,w4⟩,w5,w6,w7⟩

omit [DecidableEq α] in
theorem cut {D1 D2 : α → Prop}
    (miss : ∀ p, s.D p → ¬s.G p)
    (split : (∀ p, s.Z p → ¬s.G p) ∨ (∀ p, s.D p → s.F p → D1 p ∨ D2 p))
    {p q : α} (hp : Valid s p) (hq : Valid s q) (hit : Hit s p q) :
    (Thin s D1 p ∧ Thin s D1 q) ∨ (Right s D2 p ∧ Right s D2 q) := by
  rcases split with none | yes
  · have c := (masks s hp hq).mp hit
    have u := none p
    have v := none q
    have r := miss p
    have t := miss q
    clear none miss hit hp hq
    unfold Thin Right active
    unfold Candidate at c
    unfold both cross at *
    grind
  · exact sharp s miss yes hp hq hit

theorem five {x y v u f g d : Int}
    (loc : LocalSets H 7) (B0 : Member H (B s)) (C0 : Member H (C s)) (E0 : Member H (E s))
    (F0 : Member H s.F) (G0 : Member H s.G) (valid : ∀ p, Valid s p)
    (miss : ∀ p, s.D p → ¬s.G p)
    (X : Small s.X x) (Y : Small s.Y y) (V : Small (fun p => s.V p ∧ s.F p) v) (U : Small s.U u)
    (F : Small (fun p => s.Z p ∧ s.F p) f) (G : Small (fun p => s.Z p ∧ s.G p) g)
    (D : Small (fun p => s.D p ∧ s.F p) d)
    (l : x+v+g ≤ t) (r : y+u+f+g ≤ t)
    (tot : g=0 ∨ x+y+v+u+f+2*g+d ≤ 2*t) :
    TauLE H t := by
  apply Classical.byContradiction
  intro neg
  have piece : ∃ D1 D2 : α → Prop,
      Small D1 ((t:Int)-(x+v+g)) ∧ Small D2 ((t:Int)-(y+u+f+g)) ∧
      ((∀ p, s.Z p → ¬s.G p) ∨ (∀ p, s.D p → s.F p → D1 p ∨ D2 p)) := by
    rcases tot with h|h
    · subst g
      exact ⟨fun _ => False, fun _ => False, ⟨[],by simp; omega, fun _ => False.elim⟩,
        ⟨[],by simp; omega, fun _ => False.elim⟩,
        .inl (fun p z g => G.empty p ⟨z,g⟩)⟩
    · obtain ⟨D1,D2,d1,d2,sp⟩ := D.two (show 0 ≤ (t:Int)-(x+v+g) by omega)
        (show 0 ≤ (t:Int)-(y+u+f+g) by omega) (by omega)
      exact ⟨D1,D2,d1,d2,.inr (fun p d f => sp p ⟨d,f⟩)⟩
  obtain ⟨D1,D2,d1,d2,split⟩ := piece
  have vg : Small (fun p => s.V p ∧ both s p) v := V.restrict (fun _ h => ⟨h.1,h.2.1⟩)
  have ua : Small (fun p => s.U p ∧ active s p) u := U.restrict (fun _ h => h.1)
  have za : Small (fun p => s.Z p ∧ active s p) (f+g) :=
    (F.add G).restrict (fun p h => h.2.imp (fun fp => ⟨h.1,fp⟩) (fun gp => ⟨h.1,gp⟩))
  have h1 : Small (Thin s D1) t := (X.add (vg.add (G.add d1))).weaken (by omega)
  have h2 : Small (Right s D2) t := (Y.add (ua.add (za.add d2))).weaken (by omega)
  obtain ⟨L,L0,mL⟩ := avoid neg h1
  obtain ⟨M,M0,mM⟩ := avoid neg h2
  obtain ⟨p,q,w1,w2,w3,w4,w5,w6,w7⟩ := seven loc B0 C0 E0 F0 G0 L0 M0
  rcases cut miss split (valid p) (valid q) ⟨w1,w2,w3,w4,w5⟩ with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact w6.elim (mL p hp) (mL q hq)
  · exact w7.elim (mM p hp) (mM q hq)

#print axioms four
#print axioms five
end Extraction

-- ===== Select.lean =====
/-
Erdős 644 I. Two adaptive selections and the finite cardinalities.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 3000000
namespace Hyper.Select
open Extraction
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {T k : Nat}
abbrev D (B C E : List α) := diff (diff B C) E
abbrev U (C B E : List α) := diff (diff C B) E
abbrev V (E B C : List α) := diff (diff E B) C

theorem chooseG {X Y Z D : List α} {g h : Nat} (bad : Avoid H T) (yn : Y.Nodup) (zn : Z.Nodup)
    (cost : X.length + D.length + (Y.length - g) + (Z.length - h) ≤ T) :
    ∃ G ∈ H, Miss X G ∧ Miss D G ∧ (cap Y G).length ≤ g ∧ (cap Z G).length ≤ h := by
  obtain ⟨G,hg,m⟩ := bad (X ++ D ++ Y.take (Y.length-g) ++ Z.take (Z.length-h))
      (by simp only [List.length_append,List.length_take]; omega)
  have p : Miss (Y.take (Y.length-g)) G := fun a ha => m a (by simp [ha])
  have q : Miss (Z.take (Z.length-h)) G := fun a ha => m a (by simp [ha])
  have p' := boundTrace yn (by omega) p
  have q' := boundTrace zn (by omega) q
  exact ⟨G,hg,fun a ha => m a (by simp [ha]),fun a ha => m a (by simp [ha]),by omega,by omega⟩

theorem chooseF {X Y Z G : List α} {f l : Nat} (bad : Avoid H T) (yn : Y.Nodup) (zn : Z.Nodup)
    (yg : (cap Y G).length + f ≤ Y.length) (zg : (cap Z G).length + l ≤ Z.length)
    (cost : X.length + (Y.length-f) + (Z.length-l) ≤ T) :
    ∃ F ∈ H, Miss X F ∧ Miss (cap Y G) F ∧ Miss (cap Z G) F ∧
      (cap Y F).length ≤ f ∧ (cap Z F).length ≤ l := by
  have y := sizes Y G
  have z := sizes Z G
  obtain ⟨F,hf,m⟩ := bad (X ++ cap Y G ++ (diff Y G).take ((diff Y G).length-f) ++
      cap Z G ++ (diff Z G).take ((diff Z G).length-l))
      (by simp only [List.length_append,List.length_take];omega)
  have p : Miss ((diff Y G).take ((diff Y G).length-f)) F := fun a ha => m a (by simp [ha])
  have q : Miss ((diff Z G).take ((diff Z G).length-l)) F := fun a ha => m a (by simp [ha])
  have p' := boundTrace (A := diff Y G) (List.filter_sublist.nodup yn) (by omega) p
  have q' := boundTrace (A := diff Z G) (List.filter_sublist.nodup zn) (by omega) q
  have py : Miss (cap Y G) F := fun a ha => m a (by simp only [List.mem_append]; grind)
  have qz : Miss (cap Z G) F := fun a ha => m a (by simp only [List.mem_append]; grind)
  rw [eraseFirst py] at p'
  rw [eraseFirst qz] at q'
  exact ⟨F,hf,fun a ha => m a (by simp [ha]),py,qz,by omega,by omega⟩

variable {B C E F G : List α}
theorem nd {A L : List α} (a : A.Nodup) : (cap A L).Nodup :=
  List.filter_sublist.nodup a

theorem basic (bn : B.Nodup) (cn : C.Nodup) (en : E.Nodup)
    (good : Miss (cap C E) B) :
    (D B C E).length + (cap C B).length + (cap E B).length = B.length ∧
    (U C B E).length + (cap C B).length + (cap C E).length = C.length ∧
    (V E B C).length + (cap E B).length + (cap C E).length = E.length := by
  have a := sizes B C
  have b := sizes C B
  have c := sizes E B
  have d := sizes (diff B C) E
  have u := sizes (diff C B) E
  have v := sizes (diff E B) C
  rw [eraseFirst (turn good)] at d
  rw [eraseFirst (swap (turn good))] at u
  rw [eraseFirst (swap (turn (swap good)))] at v
  rw [inclen bn cn] at a
  rw [inclen bn en] at d
  rw [inclen en cn] at v
  unfold D U V
  omega

theorem trace {B C E F : List α} (bn : B.Nodup) (en : E.Nodup)
    (miss : Miss (cap C B) F) :
    (cap B F).length = (cap (cap E B) F).length + (cap (D B C E) F).length := by
  have e : cap (cap B F) E = cap (cap B E) F := by
    unfold cap
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro a ha
    simp [Bool.and_comm]
  have d : diff (cap B F) E = cap (D B C E) F := by
    unfold D cap diff
    simp only [List.filter_filter]
    apply List.filter_congr
    intro a ha
    by_cases hc : a ∈ C
    · have h := miss a (inc.mpr ⟨hc,ha⟩)
      simp [hc,h]
    · simp [hc,Bool.and_comm]
  have q : (cap (cap B E) F).length = (cap (cap E B) F).length := by
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (nd (nd bn))
      intro a h
      simp only [inc] at *
      grind
    · apply List.Nodup.length_le_of_subset (nd (nd en))
      intro a h
      simp only [inc] at *
      grind
  have h := sizes (cap B F) E
  rw [e,d,q] at h
  exact h.symm

theorem tracePair (bn : B.Nodup) (cn : C.Nodup)
    (en : E.Nodup) (fn : F.Nodup) (miss : Miss (cap C B) F) :
    (cap B F).length = (cap (cap E B) F).length + (cap (D B C E) F).length ∧
    (cap C F).length = (cap (cap C E) F).length + (cap (U C B E) F).length ∧
    (cap (V E B C) F).length + (cap B F).length + (cap C F).length ≤ F.length := by
  refine ⟨trace bn en miss, ?_, ?_⟩
  · have t := trace cn en (swap miss)
    have eq : (cap (cap C E) F).length = (cap (cap E C) F).length := by
      apply Nat.le_antisymm
      · apply List.Nodup.length_le_of_subset (nd (nd cn))
        intro a h
        simp only [inc] at h ⊢
        grind
      · apply List.Nodup.length_le_of_subset (nd (nd en))
        intro a h
        simp only [inc] at h ⊢
        grind
    rw [eq]
    exact t
  · have e : (V E B C).Nodup :=
      List.filter_sublist.nodup (List.filter_sublist.nodup en)
    have le : (cap (V E B C) F).length ≤ (diff (diff F B) C).length := by
      apply List.Nodup.length_le_of_subset (nd e)
      intro a h
      simp only [inc, V, indf] at h ⊢
      grind
    have m : Miss (cap F B) C := by
      intro a ha hc
      exact miss a (inc.mpr ⟨hc,(inc.mp ha).2⟩) (inc.mp ha).1
    have f := sizes F B
    have g := sizes (diff F B) C
    rw [eraseFirst m, inclen fn cn] at g
    rw [inclen fn bn] at f
    omega

def cells (B C E F G : List α) : Five.Cells α where
  X := fun p => p ∈ cap C B
  Y := fun p => p ∈ cap E B
  Z := fun p => p ∈ cap C E
  D := fun p => p ∈ D B C E
  U := fun p => p ∈ U C B E
  V := fun p => p ∈ V E B C
  F := fun p => p ∈ F
  G := fun p => p ∈ G

theorem selectedMembers (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hf : F ∈ H) (hg : G ∈ H) :
    Member H (Five.B (cells B C E F G)) ∧ Member H (Five.C (cells B C E F G)) ∧
    Member H (Five.E (cells B C E F G)) ∧ Member H (cells B C E F G).F ∧
    Member H (cells B C E F G).G := by
  refine ⟨⟨B,hb,?_⟩,⟨C,hc,?_⟩,⟨E,he,?_⟩,⟨F,hf,fun _ => Iff.rfl⟩,⟨G,hg,fun _ => Iff.rfl⟩⟩
  all_goals intro p; simp only [Five.B,Five.C,Five.E,cells,inc,D,U,V,indf] <;> grind

theorem selectedValid (good : Miss (cap C E) B)
    (fx : Miss (cap C B) F) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (fy : Miss (cap (cap E B) G) F) (fz : Miss (cap (cap C E) G) F) :
    (∀ p, Five.Valid (cells B C E F G) p) ∧ (∀ p, Four.Valid (cells B C E F G) p) ∧
    (∀ p, (cells B C E F G).D p → ¬(cells B C E F G).G p) := by
  refine ⟨?_,?_,gd⟩
  all_goals
    intro p
    have a := good p
    have b := fx p
    have c := gx p
    have d := gd p
    have e := fy p
    have f := fz p
    simp only [Five.Valid,Four.Valid,Five.B,Five.C,Five.E,cells,inc,D,U,V,indf] at a b c d e f ⊢
    grind

theorem selectedSmall (B C E F G : List α) :
    Small (cells B C E F G).X (cap C B).length ∧
    Small (cells B C E F G).Y (cap E B).length ∧
    Small (cells B C E F G).Z (cap C E).length ∧
    Small (cells B C E F G).U (U C B E).length ∧
    Small (cells B C E F G).V (V E B C).length ∧
    Small (fun p => (cells B C E F G).V p ∧ (cells B C E F G).F p) (cap (V E B C) F).length ∧
    Small (fun p => (cells B C E F G).Z p ∧ (cells B C E F G).F p) (cap (cap C E) F).length ∧
    Small (fun p => (cells B C E F G).Z p ∧ (cells B C E F G).G p) (cap (cap C E) G).length ∧
    Small (fun p => ((cells B C E F G).Y p ∨ (cells B C E F G).D p) ∧ (cells B C E F G).F p)
      (cap B F).length ∧
    Small (fun p => (cells B C E F G).D p ∧ ¬(cells B C E F G).F p) (diff (D B C E) F).length ∧
    Small (fun p => (cells B C E F G).D p ∧ (cells B C E F G).F p) (cap (D B C E) F).length := by
  refine ⟨⟨cap C B,Int.le_refl _,fun _ h => h⟩,⟨cap E B,Int.le_refl _,fun _ h => h⟩,
    ⟨cap C E,Int.le_refl _,fun _ h => h⟩,⟨U C B E,Int.le_refl _,fun _ h => h⟩,
    ⟨V E B C,Int.le_refl _,fun _ h => h⟩,⟨cap (V E B C) F,Int.le_refl _,fun _ h => inc.mpr h⟩,
    ⟨cap (cap C E) F,Int.le_refl _,fun _ h => inc.mpr h⟩,
    ⟨cap (cap C E) G,Int.le_refl _,fun _ h => inc.mpr h⟩,
    ⟨cap B F,Int.le_refl _,?_⟩,⟨diff (D B C E) F,Int.le_refl _,fun _ h => indf.mpr h⟩,
    ⟨cap (D B C E) F,Int.le_refl _,fun _ h => inc.mpr h⟩⟩
  intro p h
  simp only [cells,D,indf,inc] at h ⊢
  grind

theorem disjoint {P Q : List α} (h : Miss P Q) : (cap P Q).length = 0 := by
  apply List.length_eq_zero_iff.mpr
  cases e : cap P Q with
  | nil => rfl
  | cons a A =>
    have m : a ∈ cap P Q := by simp [e]
    exact (h a (inc.mp m).1 (inc.mp m).2).elim

#print axioms chooseG
#print axioms chooseF
#print axioms basic
#print axioms tracePair
#print axioms selectedMembers
#print axioms selectedValid
#print axioms selectedSmall
#print axioms disjoint
end Hyper.Select

-- ===== Tiny.lean =====
/-
Erdős 644 I. The two smallest ranks and the integer threshold.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 2000000
namespace Tiny
open Hyper Extraction
variable {α : Type} [DecidableEq α] {H : List (List α)} {k : Nat}

omit [DecidableEq α] in
theorem twoLabels {A : List α} (h1 : A.length ≥ 1) (h2 : A.length ≤ 2) :
    ∃ x y : α, ∀ p ∈ A, p=x ∨ p=y := by
  cases A with
  | nil => simp at h1
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x,x,by simp⟩
    | cons y ys =>
      have hl : ys.length = 0 := by simp only [List.length_cons] at h2; omega
      have he := List.length_eq_zero_iff.mp hl
      exact ⟨x,y,by simp [he]⟩

omit [DecidableEq α] in
theorem trap (uni : Uniform H k) (hk : 1 ≤ k) (hi : k ≤ 2)
    (av : Avoid H 2) (x : α) :
    ∃ B C D : α → Prop, Member H B ∧ Member H C ∧ Member H D ∧
      (∀ p q, (B p ∨ B q) → (C p ∨ C q) → (D p ∨ D q) → p ≠ x ∧ q ≠ x) := by
  obtain ⟨L,l,u⟩ := av [x] (by simp)
  have e := (uni L l).2
  obtain ⟨y,z,m⟩ := twoLabels (A:=L) (by omega) (by omega)
  obtain ⟨M,r,v⟩ := av [x,y] (by simp)
  obtain ⟨N,s,w⟩ := av [x,z] (by simp)
  have lx := u x (by simp)
  have mx := v x (by simp)
  have my := v y (by simp)
  have nx := w x (by simp)
  have nz := w z (by simp)
  refine ⟨fun p => p ∈ L, fun p => p ∈ M, fun p => p ∈ N,
    ⟨L,l,fun _ => Iff.rfl⟩, ⟨M,r,fun _ => Iff.rfl⟩, ⟨N,s,fun _ => Iff.rfl⟩, ?_⟩
  intro p q a b c
  have one := m p
  have two := m q
  clear u v w m
  grind

theorem small (uni : Uniform H k) (loc : LocalSets H 7) (hk : 1 ≤ k) (hi : k ≤ 2) :
    TauLE H 2 := by
  apply Classical.byContradiction
  intro neg
  have av : Avoid H 2 := avoid_of_not (fun h => neg (liftBound h))
  obtain ⟨L,l,_⟩ := av [] (by simp)
  have e := (uni L l).2
  obtain ⟨x,y,m⟩ := twoLabels (A:=L) (by omega) (by omega)
  obtain ⟨B,C,D,b,c,d,X⟩ := trap uni hk hi av x
  obtain ⟨E,F,G,f,g,h,Y⟩ := trap uni hk hi av y
  have a : Member H (fun p => p ∈ L) := ⟨L,l,fun _ => Iff.rfl⟩
  obtain ⟨p,q,pa,pb,pc,pd,pe,pf,pg⟩ := seven loc a b c d f g h
  have s := X p q pb pc pd
  have t := Y p q pe pf pg
  exact pa.elim (fun i => (m p i).elim s.1 t.1) (fun i => (m q i).elim s.2 t.2)

theorem range (hk : 3 ≤ k) :
    let t := (27*k+31)/32
    (6*t ≥ 5*k+2 ∨ (k=7 ∧ t=6) ∨ (k=13 ∧ t=11)) ∧ t ≤ k ∧ 27*k ≤ 32*t := by
  dsimp
  by_cases g : 32 ≤ k
  · omega
  have cases : ∀ i : Fin 32, i.val ≥ 3 →
      (let t := (27*i.val+31)/32
       (6*t ≥ 5*i.val+2 ∨ (i.val=7 ∧ t=6) ∨ (i.val=13 ∧ t=11)) ∧ t ≤ i.val ∧
       27*i.val ≤ 32*t) := by decide
  exact cases ⟨k,by omega⟩ hk

#print axioms small
#print axioms range
end Tiny

-- ===== Lower.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Integer routing for the unrestricted seven-edge problem.
-/
set_option maxHeartbeats 4000000
namespace Route
open Stability
variable {k t x y z g r f : Int}

structure Base (k t x y z : Int) : Prop where
  big : 3 ≤ k
  near : 27*k ≤ 32*t
  lim : t ≤ k
  xy : x ≥ y
  yz : y ≥ z
  nz : z ≥ 0
  lex : 2*x+y ≤ 2*k-t+1
  lo : 2*y ≥ 2*t-k
  up : z ≤ x+y-3*t+2*k-1
  bot : z ≥ x-k+t ∨ z ≥ 5*t-4*k+x-y+1
  deficit : 2 ≤ 11*k-13*t

theorem base (H : Inputs k t x y z) (near : 27*k ≤ 32*t) : Base k t x y z :=
  ⟨H.big,near,H.limit,H.xy,H.yz,H.nz,H.lex,lowerY H,(constraints H).1,
   (constraints H).2,(profile H).1⟩

-- g and f are allowances on Z, r is the number to exclude in Y at the second query.
structure Choice (k t x y z g r f : Int) : Prop where
  first : g = max 0 (k-t+z-x+1)
  reserve : r = max (k-x-y+1) (3*k-3*t-z+g-1)
  second : f = max 0 (y+z+r-t)

theorem existChoice (k t x y z : Int) : ∃ g r f, Choice k t x y z g r f :=
  ⟨_,_,_,rfl,rfl,rfl⟩

theorem guards (h : Base k t x y z) (c : Choice k t x y z g r f) :
    1 ≤ x ∧ 0 ≤ k-x-y ∧ 0 ≤ k-y-z ∧ 0 ≤ k-x-z ∧
    0 ≤ g ∧ 0 ≤ f ∧ g+f ≤ z ∧ 0 ≤ r ∧ r ≤ x ∧
    k-x+1+z-g ≤ t ∧ y+r+z-f ≤ t ∧ x-r+(k-x-y) < x ∧
    k-y-z+f ≤ 2*t-k ∧ k-z+f+x-1 ≤ 5*t-3*k ∧ g ≤ f ∧
    y+(k-x-z)+g ≤ t ∧ x+(k-y-z)+g+f ≤ t := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases c with ⟨_,_,_⟩
  omega

theorem short {p q : Int} (h : Base k t x y z) (c : Choice k t x y z g r f)
    (hx : x ≤ p) (hp : p ≤ k-y-z+f) (hq : q < x) (hq0 : 0 ≤ q)
    (fail : ¬ Fits449 k t p y q) :
    q ≤ p+y-3*t+2*k-1 := by
  have gd := guards h c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,j1,j2,_⟩ := gd
  have := h.lo
  have := h.xy
  have := h.big
  have := h.near
  apply Classical.byContradiction
  intro hn
  by_cases a : y ≥ q
  · apply fail
    apply fit449 <;> omega
  · apply fail
    apply mirror449
    apply fit449 <;> omega

theorem auxBound (h : Base k t x y z) (c : Choice k t x y z g r f) : g = 0 ∨
      (4*k-5*t+x-z+2*f-1 ≤ 0 ∧ 5*k-5*t-2*z+2*g+3*f-x-1 ≤ 0 ∧
       y+f+(k-x-z) ≤ t ∧ 3*k-3*t+f-1 ≤ t) := by
    rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
    rcases c with ⟨aa,bb,cc⟩
    by_cases g0 : g=0
    · exact .inl g0
    right
    have ga : g = k-t+z-x+1 := by omega
    have fa : f = g ∨ f = y+z+4*k-5*t-x := by omega
    clear aa bb cc g0
    rcases fa with h|h <;> omega
end Route

-- ===== Close.lean =====
namespace Route
variable {k t x y z g r f : Int}
theorem simple {q i j o g k t x y z f : Int}
    (x1 : 0 ≤ y) (x2 : 0 ≤ g) (_x3 : 0 ≤ j) (x4 : j ≤ f) (x5 : x+(k-y-z)+g+f ≤ t)
    (x6 : y+f+(k-x-z) ≤ t) (x7 : o ≤ k-x-z) (x8 : q+z ≤ t)
    (x9 : k+x+q+j ≤ 2*t) (h0 : 2*k+i+2*j+o ≤ 3*t) :
    ∃ a : Int, 0 ≤ a ∧ a ≤ y ∧
      y+j+o ≤ t ∧ a+q+z ≤ t ∧ y-a+x+j+(k-y-z) ≤ t ∧
      (y+j+o)+(a+q+z)+(y-a+x+j+(k-y-z))+(k-x-y-(q-i)) ≤ 3*t := by
  exact ⟨max 0 (x+j+k-z-t),by omega⟩

theorem total {p q i j o g k t x y z f : Int}
    (h1 : 5*k-5*t-2*z+2*g+3*f-x-1 ≤ 0)
    (h2 : x ≤ p) (h3 : j ≤ f) (h4 : o+p+q ≤ k) (h5 : o ≤ k-x-z)
    (h6 : ¬ x+y+o+(k-y-z)+2*g+j+(q-i) ≤ 2*t) :
    2*k+i+2*j+o ≤ 3*t := by
  apply Classical.byContradiction
  intro neg
  have hm : q-i ≤ 3*k-3*t-x+2*f-1 := by omega
  clear neg h2 h4
  omega

theorem finish {p q i j o : Int} (h : Base k t x y z) (c : Choice k t x y z g r f)
    (hx : x ≤ p) (hp : p ≤ k-y-z+j) (_hq : q < x)
    (qt : q ≤ p+y-3*t+2*k-1) (_hI : 0 ≤ i) (_hi : i ≤ q) (hj : 0 ≤ j) (jf : j ≤ f)
    (_ho : 0 ≤ o) (ov : o ≤ k-x-z) (op : o+p+q ≤ k)
    (_dh : q-i ≤ k-x-y) :
    (g = 0 ∨ x+y+o+(k-y-z)+2*g+j+(q-i) ≤ 2*t) ∨
    (∃ a : Int, 0 ≤ a ∧ a ≤ y ∧
      y+j+o ≤ t ∧ a+q+z ≤ t ∧ y-a+x+j+(k-y-z) ≤ t ∧
      (y+j+o)+(a+q+z)+(y-a+x+j+(k-y-z))+(k-x-y-(q-i)) ≤ 3*t) := by
  have gd := guards h c
  have aux := auxBound h c
  have last := gd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have gg := gd.2.2.2.2.1
  have yl : 0 ≤ y := Int.le_trans h.nz h.yz
  clear h c gd
  by_cases g0 : g=0
  · exact .inl (.inl g0)
  obtain ⟨e1,e2,e3,e4⟩ := aux.resolve_left g0
  by_cases ss : x+y+o+(k-y-z)+2*g+j+(q-i) ≤ 2*t
  · exact .inl (.inr ss)
  have sh := total e2 hx jf op ov ss
  right
  clear ss e2 _hI _hi _dh g0 _ho hx op _hq
  have qb : q ≤ 3*k-3*t-z+f-1 := by omega
  clear hp qt
  exact simple yl gg hj jf last e3 ov (by omega) (by omega) sh
#print axioms finish
end Route

-- ===== Join.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Selection of the two actual response edges and final covers.
-/

set_option maxHeartbeats 4000000
namespace Hyper.Round10
open Select Pack7
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat} {g r f : Int}

theorem forced (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (hf : F ∈ H)
    (yEq : (cap C B).length = y)
    (early : Early H x y) (base : Route.Base k t x y z)
    (cc : Route.Choice k t x y z g r f)
    (miss : Miss (cap C B) F)
    (hp : ((cap C F).length : Int) ≤ (k:Int)-y-z+f) (hq : (cap B F).length < x) :
    x ≤ (cap C F).length ∧
    ((cap B F).length : Int) ≤ ((cap C F).length : Int)+y-3*t+2*k-1 := by
  have bc := inclen (un B hb).1 (un C hc).1
  have hx := early B hb C hc F hf (swap miss) (.inl (by omega)) hq
  have ne := no449 un (liftLocal loc) av hb hf hc (swap (turn (swap miss)))
  rw [bc, yEq, inclen (un F hf).1 (un C hc).1] at ne
  exact ⟨hx,Route.short base cc (by omega) hp (by omega) (by omega) ne⟩

theorem twoEdges (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Early H x y) (base : Route.Base k t x y z)
    (cc : Route.Choice k t x y z g r f) :
    ∃ G ∈ H, ∃ F ∈ H, Miss (cap C B) G ∧ Miss (D B C E) G ∧
    ((cap (cap C E) G).length : Int) ≤ g ∧ Miss (cap C B) F ∧
    Miss (cap (cap E B) G) F ∧ Miss (cap (cap C E) G) F ∧
    ((cap (cap C E) F).length : Int) ≤ f ∧ (cap B F).length < x := by
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨hx,hd,h0,h1,ng,nf,gf,nr,rx,cg,cf,weak,h2,h3,gf',h4,h5⟩ := Route.guards base cc
  clear h0 h1 h2 h3 h4 h5 el lv hd
  have cost : (cap C B).length + (D B C E).length + ((cap E B).length - (x-1)) +
      ((cap C E).length - g.toNat) ≤ t := by omega
  obtain ⟨G,hg,gx,gd,gy,gz⟩ := chooseG av (nd en) (nd cn) cost
  clear cost cg
  have ⟨ag,bg,ex⟩ := tracePair bn cn en (un G hg).1 gx
  clear ex
  have d0 := disjoint gd
  have ug := sizes (U C B E) G
  have capg : ((cap C G).length : Int) ≤ (k:Int)-y-z+g := by omega
  have ⟨_,ql⟩ := forced un loc av hb hc hg yEq early base cc gx (by omega) (by omega)
  clear ug bg cl lu gf'
  have rr := cc.reserve
  have r1 : 3*(k:Int)-3*t-z+g-1 ≤ r := by rw [rr]; exact Int.le_max_right _ _
  clear rr
  have yroom : (cap (cap E B) G).length + ((x:Int)-r).toNat ≤ (cap E B).length := by omega
  clear capg ql r1 gy d0 ag
  have zroom : (cap (cap C E) G).length + f.toNat ≤ (cap C E).length := by omega
  have cost' : (cap C B).length + ((cap E B).length - ((x:Int)-r).toNat) +
      ((cap C E).length - f.toNat) ≤ t := by omega
  obtain ⟨F,hf,fx,fy,fz,af,bf⟩ := chooseF av (nd en) (nd cn) yroom zroom cost'
  clear cost' zroom yroom cf gf nr
  have df := sizes (D B C E) F
  have q := trace bn en fx
  exact ⟨G,hg,F,hf,gx,gd,by omega,fx,fy,fz,by omega,by omega⟩

#print axioms twoEdges
end Hyper.Round10

-- ===== Main.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Unrestricted finite-family upper bound for Erdős #644, Part I.
-/
set_option maxHeartbeats 4000000
namespace Hyper.Round10
open Select Pack7
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat} {g r f : Int}

theorem close (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Early H x y) (base : Route.Base k t x y z)
    (cc : Route.Choice k t x y z g r f) : TauLE H t := by
  obtain ⟨G,hg,F,hf,gx,gd,gz,fx,fy,fz,jf,qx⟩ :=
    twoEdges un loc av hb hc he good xEq yEq zEq early base cc
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨fn,fl⟩ := un F hf
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨i1,i2,i3⟩ := tracePair bn cn en fn fx
  have df := sizes (D B C E) F
  have uf := sizes (U C B E) F
  have vf := sizes (V E B C) F
  have capf : ((cap C F).length : Int) ≤ (k:Int)-y-z+((cap (cap C E) F).length : Int) := by omega
  obtain ⟨xp,qs⟩ := forced un loc av hb hc hf yEq early base cc fx (by omega) qx
  have ov : ((cap (V E B C) F).length : Int) ≤ (k:Int)-x-z := by omega
  have ok := Route.finish (i:=((cap (cap E B) F).length : Int)) base cc
    (by omega) capf (by omega) qs (by omega) (by omega) (by omega) jf (by omega) ov
    (by omega) (by omega)
  clear xp qs qx i2 i3 uf vf fl capf el lv
  obtain ⟨b0,c0,e0,f0,g0⟩ := selectedMembers hb hc he hf hg
  obtain ⟨v5,v4,miss⟩ := selectedValid good fx gx gd fy fz
  obtain ⟨X,Y,Z,U0,_,O,J,GZ,Q,N,D0⟩ := selectedSmall B C E F G
  rcases ok with yes | ⟨a,ha,ay,l1,l2,l3,tot⟩
  · have p := (Route.guards base cc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact Extraction.five (s:=cells B C E F G) loc b0 c0 e0 f0 g0 v5 miss
      X Y O U0 J (GZ.weaken gz) D0 (by omega) (by omega) (by omega)
  · exact Extraction.four (s:=cells B C E F G) loc b0 c0 e0 f0 v4
      X Y Z U0 O J Q N ha (by omega) (by omega) (by omega) (by omega) (by omega)

/-- For every finite family on any vertex type. No cardinality restriction on the ambient type. -/
theorem unrestricted (un : Uniform H k) (loc : LocalSets H 7) (hk : 2 ≤ k) :
    TauLE H ((27*k+31)/32) := by
  by_cases lo : k ≤ 2
  · have ke : k = 2 := by omega
    subst k
    exact Tiny.small un loc (by decide) (by decide)
  let t := (27*k+31)/32
  have large : 3 ≤ k := by omega
  obtain ⟨near,lim,goal⟩ := Tiny.range large
  apply Classical.byContradiction
  intro bad
  have av : Avoid H t := avoid_of_not (fun h => bad (liftBound h))
  obtain ⟨C,hc,E,he,B,hb,good,early,inp⟩ := reduction un loc bad large near lim
  have base := Route.base inp (by omega)
  obtain ⟨g,r,f,cc⟩ := Route.existChoice k t (cap E B).length (cap C B).length (cap C E).length
  exact bad (close un loc av hb hc he good rfl rfl rfl early base cc)

theorem allRanks (un : Uniform H k) (loc : LocalSets H 7) (hk : 1 ≤ k) :
    TauLE H (max 2 ((27*k+31)/32)) := by
  by_cases h : 2 ≤ k
  · have eq : max 2 ((27*k+31)/32) = ((27*k+31)/32) := by omega
    rw [eq]
    exact unrestricted un loc h
  · have eq : k = 1 := by omega
    subst k
    exact Tiny.small un loc hk (by decide)

#print unrestricted
#print axioms unrestricted
#print axioms allRanks
end Hyper.Round10

-- ===== Infinite.lean =====
/-
Erdős 644 I. Extension to arbitrary families of finite sets.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 3000000
namespace Hyper.Arbitrary
variable {α : Type}

/-- A family is a predicate on subsets of the vertex type. -/
def Rank (H : (α → Prop) → Prop) (k : Nat) : Prop :=
  ∀ A, H A → ∃ L : List α, L.Nodup ∧ L.length = k ∧ ∀ p, A p ↔ p ∈ L

/-- Every selection of seven edges, allowing repetitions, is hit by two
points. The two points are allowed to coincide. -/
def Seven (H : (α → Prop) → Prop) : Prop :=
  ∀ e : Fin 7 → α → Prop, (∀ i, H (e i)) →
    ∃ p q : α, ∀ i, e i p ∨ e i q

def Transversal (H : (α → Prop) → Prop) (m : Nat) : Prop :=
  ∃ X : List α, X.Nodup ∧ X.length ≤ m ∧ ∀ A, H A → ∃ p ∈ X, A p

def Sub (H : (α → Prop) → Prop) (F : List (List α)) : Prop :=
  ∀ L ∈ F, L.Nodup ∧ H (fun p => p ∈ L)

variable {H : (α → Prop) → Prop} {k t : Nat}

theorem collect (L : List α)
    (witness : ∀ x ∈ L, ∃ F, Sub (fun A => H A ∧ ¬A x) F ∧ ¬Bound F t) :
    ∃ F, Sub H F ∧ ∀ x ∈ L, ∀ X : List α, X.length ≤ t →
      ∃ A ∈ F, x ∉ A ∧ Miss X A := by
  induction L with
  | nil => exact ⟨[],by simp [Sub]⟩
  | cons x L ih =>
    obtain ⟨F,hf,no⟩ := witness x List.mem_cons_self
    obtain ⟨G,hg,prior⟩ := ih (fun y hy => witness y (List.mem_cons_of_mem _ hy))
    refine ⟨F++G, ?_, ?_⟩
    · intro A ha
      rcases List.mem_append.mp ha with a | a
      · exact ⟨(hf A a).1,(hf A a).2.1⟩
      · exact hg A a
    · intro y hy X hx
      rcases List.mem_cons.mp hy with eq | old
      · subst y
        obtain ⟨A,a,m⟩ := avoid_of_not no X hx
        exact ⟨A,List.mem_append.mpr (.inl a),(hf A a).2.2,m⟩
      · obtain ⟨A,a,u,m⟩ := prior y old X hx
        exact ⟨A,List.mem_append.mpr (.inr a),u,m⟩

theorem someEdge (bad : ¬Transversal H t) : ∃ A, H A := by
  apply Classical.byContradiction
  intro empty
  exact bad ⟨[],by simp,by simp,fun A ha => (empty ⟨A,ha⟩).elim⟩

theorem finiteWitness [DecidableEq α] (rank : Rank H k) (bad : ¬Transversal H t) :
    ∃ F, Sub H F ∧ ¬Bound F t := by
  induction t generalizing H with
  | zero =>
    obtain ⟨A,ha⟩ := someEdge bad
    obtain ⟨L,n,_,e⟩ := rank A ha
    have eq : A = (fun p => p ∈ L) := funext (fun p => propext (e p))
    rw [eq] at ha
    refine ⟨[L], ?_, ?_⟩
    · intro M hm
      rw [List.mem_singleton.mp hm]
      exact ⟨n,ha⟩
    · rintro ⟨X,hx,hit⟩
      obtain ⟨p,hp,_⟩ := hit L List.mem_cons_self
      rw [List.length_eq_zero_iff.mp (by omega : X.length = 0)] at hp
      simp at hp
  | succ t ih =>
    obtain ⟨A,ha⟩ := someEdge bad
    obtain ⟨L,n,_,e⟩ := rank A ha
    have eq : A = (fun p => p ∈ L) := funext (fun p => propext (e p))
    rw [eq] at ha
    have lower : ∀ x ∈ L, ∃ F, Sub (fun A => H A ∧ ¬A x) F ∧ ¬Bound F t := by
      intro x _
      apply ih (fun E h => rank E h.1)
      rintro ⟨X,_,size,hit⟩
      obtain ⟨Y,ny,sy,mem⟩ := thin (x::X)
      refine bad ⟨Y,ny,by rw [List.length_cons] at sy; omega, ?_⟩
      intro E h
      by_cases yes : E x
      · exact ⟨x,(mem x).mpr List.mem_cons_self,yes⟩
      · obtain ⟨p,hp,u⟩ := hit E ⟨h,yes⟩
        exact ⟨p,(mem p).mpr (List.mem_cons_of_mem _ hp),u⟩
    obtain ⟨F,hf,w⟩ := collect L lower
    refine ⟨L::F, ?_, ?_⟩
    · intro M hm
      rcases List.mem_cons.mp hm with h|h
      · subst M
        exact ⟨n,ha⟩
      · exact hf M h
    · rintro ⟨X,hx,hit⟩
      obtain ⟨x,xm,xl⟩ := hit L List.mem_cons_self
      obtain ⟨M,hm,m,miss⟩ := w x xl (X.erase x) (by rw [List.length_erase_of_mem xm]; omega)
      obtain ⟨p,hp,pe⟩ := hit M (List.mem_cons_of_mem _ hm)
      have ne : p ≠ x := fun eq => m (eq ▸ pe)
      exact miss p ((List.mem_erase_of_ne ne).mpr hp) pe

theorem toLocal {F : List (List α)} (sub : Sub H F) (loc : Seven H) :
    LocalSets F 7 := by
  intro L _ inside ne short
  obtain ⟨A,ha⟩ : ∃ A, A ∈ L := by
    cases L with
    | nil => exact (ne rfl).elim
    | cons A L => exact ⟨A,List.mem_cons_self⟩
  let edge (i : Fin 7) := L.getD i.val A
  have exist : ∀ i : Fin 7, edge i ∈ L := by
    intro i
    unfold edge
    rw [List.getD_eq_getElem?_getD]
    by_cases h : i.val < L.length
    · rw [List.getElem?_eq_getElem h]
      exact List.getElem_mem h
    · rw [List.getElem?_eq_none (by omega)]
      exact ha
  obtain ⟨p,q,h⟩ := loc (fun i u => u ∈ edge i) (fun i => (sub _ (inside _ (exist i))).2)
  refine ⟨p,q,?_⟩
  intro E he
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp he
  have use := h ⟨i,by omega⟩
  have eq : edge ⟨i,by omega⟩ = E := by
    simp only [edge,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,e]
  rw [eq] at use
  exact use

theorem transfer (rank : Rank H k) (loc : Seven H)
    (finite : ∀ F : List (List α), Uniform F k → LocalSets F 7 → TauLE F t) :
    Transversal H t := by
  classical
  apply Classical.byContradiction
  intro bad
  obtain ⟨F,hf,no⟩ := finiteWitness rank bad
  have un : Uniform F k := by
    intro E he
    obtain ⟨n,h⟩ := hf E he
    obtain ⟨M,m,sz,eq⟩ := rank _ h
    have le := n.length_le_of_subset (show E ⊆ M from fun p hp => (eq p).mp hp)
    have ge := m.length_le_of_subset (show M ⊆ E from fun p hp => (eq p).mpr hp)
    exact ⟨n,by omega⟩
  obtain ⟨X,_,len,hit⟩ := finite F un (toLocal hf loc)
  exact no ⟨X,len,hit⟩

theorem unrestricted (rank : Rank H k) (loc : Seven H) (hk : 2 ≤ k) :
    Transversal H ((27*k+31)/32) := by
  classical
  exact transfer rank loc (fun _ un l => Round10.unrestricted un l hk)

theorem allRanks (rank : Rank H k) (loc : Seven H) (hk : 1 ≤ k) :
    Transversal H (max 2 ((27*k+31)/32)) := by
  classical
  exact transfer rank loc (fun _ un l => Round10.allRanks un l hk)

#print axioms finiteWitness
#print axioms toLocal
#print axioms transfer
#print axioms unrestricted
#print axioms allRanks
end Hyper.Arbitrary

-- [verified] Definition-unfolded statement for review.
theorem erdos644_bound_27_32 {α : Type} {k : Nat} (hk : 2 ≤ k)
    (H : (α → Prop) → Prop)
    (rank : ∀ A, H A → ∃ L : List α, L.Nodup ∧ L.length = k ∧ ∀ p, A p ↔ p ∈ L)
    (local7 : ∀ e : Fin 7 → α → Prop, (∀ i, H (e i)) →
      ∃ p q : α, ∀ i, e i p ∨ e i q) :
    ∃ X : List α, X.Nodup ∧ 32 * X.length ≤ 27*k + 31 ∧ ∀ A, H A → ∃ p ∈ X, A p := by
  obtain ⟨X,hx,len,hit⟩ := Hyper.Arbitrary.unrestricted rank local7 hk
  exact ⟨X,hx,by omega,hit⟩

#print erdos644_bound_27_32
#print axioms erdos644_bound_27_32
namespace Hyper.Arbitrary

def units (A : Bool → Prop) := ∃ b : Bool, ∀ p, A p ↔ p=b

theorem exception :
    Rank units 1 ∧ Seven units ∧ Transversal units 2 ∧ ¬Transversal units 1 := by
  have r : Rank units 1 := by
    rintro A ⟨b,e⟩
    exact ⟨[b], by simp, rfl, fun p => by simpa using e p⟩
  have l : Seven units := by
    intro E h
    refine ⟨false,true,?_⟩
    intro i
    obtain ⟨b,e⟩ := h i
    cases b with
    | false => exact .inl ((e false).mpr rfl)
    | true => exact .inr ((e true).mpr rfl)
  refine ⟨r,l,allRanks r l (by decide),?_⟩
  rintro ⟨L,nd,le,hit⟩
  have both : ∀ b : Bool, b ∈ L := by
    intro b
    obtain ⟨p,hp,e⟩ := hit (fun p => p=b) ⟨b, fun _ => Iff.rfl⟩
    exact e ▸ hp
  have large : [false,true].length ≤ L.length :=
    List.Nodup.length_le_of_subset (by decide) (fun p _ => both p)
  simp at large
  omega
#print axioms exception
end Hyper.Arbitrary

-- ===== Arithmetic.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Integer routing for the unrestricted seven-edge problem.
-/
set_option maxHeartbeats 4000000
namespace R11
open Stability
variable {k t x y z g r f : Int}

structure Base (k t x y z : Int) : Prop where
  big : 3 ≤ k
  near : 59*k ≤ 70*t ∧ (59*k+2 ≤ 70*t ∨ ∃ u : Int, k=2*u)
  lim : t ≤ k
  xy : x ≥ y
  yz : y ≥ z
  nz : z ≥ 0
  lex : 2*x+y ≤ 2*k-t+1
  lo : 2*y ≥ 2*t-k
  up : z ≤ x+y-3*t+2*k-1
  bot : z ≥ x-k+t ∨ z ≥ 5*t-4*k+x-y+1
  deficit : 2 ≤ 11*k-13*t

theorem base (H : Inputs k t x y z) (near : 59*k ≤ 70*t ∧ (59*k+2 ≤ 70*t ∨ ∃ u : Int, k=2*u)) : Base k t x y z :=
  ⟨H.big,near,H.limit,H.xy,H.yz,H.nz,H.lex,lowerY H,(constraints H).1,
   (constraints H).2,(profile H).1⟩

-- g and f are allowances on Z, r is the number to exclude in Y at the second query.
structure Choice (k t x y z g r f : Int) : Prop where
  first : g = max 0 (k-t+z-x+1)
  reserve : r = max (k-x-y+1) (3*k-3*t-z+g-1)
  second : f = max 0 (y+z+r-t)

theorem existChoice (k t x y z : Int) : ∃ g r f, Choice k t x y z g r f :=
  ⟨_,_,_,rfl,rfl,rfl⟩

theorem guards (h : Base k t x y z) (c : Choice k t x y z g r f) :
    1 ≤ x ∧ 0 ≤ k-x-y ∧ 0 ≤ k-y-z ∧ 0 ≤ k-x-z ∧
    0 ≤ g ∧ 0 ≤ f ∧ g+f ≤ z ∧ 0 ≤ r ∧ r ≤ x ∧
    k-x+1+z-g ≤ t ∧ y+r+z-f ≤ t ∧ x-r+(k-x-y) < x ∧
    k-y-z+f ≤ 2*t-k ∧ k-z+f+x-1 ≤ 5*t-3*k ∧ g ≤ f ∧
    y+(k-x-z)+g ≤ t ∧ x+(k-y-z)+g+f ≤ t := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases c with ⟨_,_,_⟩
  omega

theorem short {p q : Int} (h : Base k t x y z) (c : Choice k t x y z g r f)
    (hx : x ≤ p) (hp : p ≤ k-y-z+f) (hq : q < x) (hq0 : 0 ≤ q)
    (fail : ¬ Fits449 k t p y q) :
    q ≤ p+y-3*t+2*k-1 := by
  have gd := guards h c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,j1,j2,_⟩ := gd
  have := h.lo
  have := h.xy
  have := h.big
  have := h.near.1
  apply Classical.byContradiction
  intro hn
  by_cases a : y ≥ q
  · apply fail
    apply fit449 <;> omega
  · apply fail
    apply mirror449
    apply fit449 <;> omega

theorem auxBound (h : Base k t x y z) (c : Choice k t x y z g r f) (g0 : g ≠ 0) :
    4*k-5*t+x-z+2*f-1 ≤ 0 ∧ y+f+(k-x-z) ≤ t ∧ 3*k-3*t+f-1 ≤ t := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases c with ⟨aa,bb,cc⟩
  have ga : g = k-t+z-x+1 := by omega
  have fa : f = g ∨ f = y+z+4*k-5*t-x := by omega
  clear aa bb cc
  rcases fa with h|h <;> omega

variable {q i j o h a b c d e : Int}

structure Hard (k t x y z g r f q i j o h : Int) : Prop where
  B : Base k t x y z
  C : Choice k t x y z g r f
  gn : g ≠ 0
  fi : j ≤ f
  j0 : 0 ≤ j
  oh : o ≤ k-x-z
  qo : q+o+x ≤ k
  qf : q ≤ 3*k-3*t-z+j-1
  hg : h ≤ 3*k-3*t-z+g-1
  five : 2*t < x+y+(k-x-z)+(k-y-z)+2*g+j+q-i
  four : 3*t < 2*k+i+2*j+o

theorem shape (H : Hard k t x y z g r f q i j o h) :
    g=k-t+z-x+1 ∧ f=y+z+4*k-5*t-x := by
  rcases H with ⟨⟨_,_,_,_,_,_,_,_,_,_,_⟩,⟨aa,bb,cc⟩,_,_,_,_,_,_,_,_,_⟩
  have ga : g = k-t+z-x+1 := by omega
  have fa : f = g ∨ f = y+z+4*k-5*t-x := by omega
  clear aa bb cc
  refine ⟨ga,fa.resolve_left ?_⟩
  intro fg
  have hi : q-i ≤ 3*k-3*t-x+2*f-1 := by omega
  have h0 : 5*k-5*t-2*z+2*g+3*f-x-1 ≤ 0 := by omega
  omega

theorem budget (H : Hard k t x y z g r f q i j o h) :
    let M := x+k-z+j+g-t
    0 ≤ M ∧ M ≤ y ∧ y+o+j ≤ t ∧ M+q+z ≤ t ∧ k+2*M ≤ 2*t ∧ x+M ≤ t := by
  obtain ⟨ga,fa⟩ := shape H
  have hh := H.B.near.2
  rcases H with ⟨⟨_,_,_,_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_⟩
  dsimp
  rcases hh with hh|⟨u,hu⟩ <;> omega

structure Last (k t x y z g r f q i j o h a b c d e : Int) : Prop where
  H : Hard k t x y z g r f q i j o h
  a0 : 0 ≤ a
  cap : a ≤ x+k-z+j+g-t
  b0 : 0 ≤ b
  bv : b ≤ k-x-z
  c0 : 0 ≤ c
  cz : c ≤ z
  dc : d ≤ q-i
  ec : e ≤ k-x-y-q+i
  dn : t < d+y+(k-x-z)+g
  blk : 2*t < y+o+j+a+q+z+e
  eq3 : x+a+d+e+b+c+2*t ≤ 3*k+1

theorem endBounds (S : Last k t x y z g r f q i j o h a b c d e) :
    a+c ≤ t ∧ k+z+c+b ≤ 2*t ∧ a+h+g+c ≤ t ∧
    (k+z-a+b > t+x → y+(k-x-z)+2*g+a+h+c+d+e ≤ 2*t) := by
  obtain ⟨ga,fa⟩ := shape S.H
  rcases S with ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_⟩
  omega

theorem splitFinal (S : Last k t x y z g r f q i j o h a b c d e)
    (yes : k+z-a+b ≤ t+x) :
    ∃ T Q L : Int, 0 ≤ T ∧ T ≤ x ∧ 0 ≤ Q ∧ Q ≤ z-c+b ∧ 0 ≤ L ∧ L ≤ k-x-z-b ∧
      a+c+T+Q+L ≤ t ∧ k+a-c-T-Q-L ≤ t ∧ k+z-a+b-T ≤ t := by
  obtain ⟨_,_,_,_,num,xt⟩ := budget S.H
  obtain ⟨ac,kz,_,_⟩ := endBounds S
  have hx := S.H.B.xy
  have hy := S.H.B.yz
  have hz := S.H.B.nz
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩
  let T := max 0 (k+z-a+b-t)
  let P := max 0 (k+a-c-T-t)
  let Q := min P (z-c+b)
  exact ⟨T,Q,P-Q,by unfold Q P T; omega⟩
end R11

-- ===== Choose.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Selection of the two actual response edges and final covers.
-/
set_option maxHeartbeats 4000000
namespace Hyper.Round11
open Select Pack7
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat} {g r f : Int}

theorem forced (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (hf : F ∈ H)
    (yEq : (cap C B).length = y)
    (early : Early H x y) (base : R11.Base k t x y z)
    (cc : R11.Choice k t x y z g r f)
    (miss : Miss (cap C B) F)
    (hp : ((cap C F).length : Int) ≤ (k:Int)-y-z+f) (hq : (cap B F).length < x) :
    x ≤ (cap C F).length ∧
    ((cap B F).length : Int) ≤ ((cap C F).length : Int)+y-3*t+2*k-1 := by
  have bc := inclen (un B hb).1 (un C hc).1
  have hx := early B hb C hc F hf (swap miss) (.inl (by omega)) hq
  have ne := no449 un (liftLocal loc) av hb hf hc (swap (turn (swap miss)))
  rw [bc, yEq, inclen (un F hf).1 (un C hc).1] at ne
  exact ⟨hx,R11.short base cc (by omega) hp (by omega) (by omega) ne⟩

theorem twoRefined (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Early H x y) (base : R11.Base k t x y z)
    (cc : R11.Choice k t x y z g r f) :
    ∃ G ∈ H, ∃ F ∈ H, Miss (cap C B) G ∧ Miss (D B C E) G ∧
    ((cap (cap C E) G).length : Int) ≤ g ∧ Miss (cap C B) F ∧
    Miss (cap (cap E B) G) F ∧ Miss (cap (cap C E) G) F ∧
    ((cap (cap C E) F).length : Int) ≤ f ∧ (cap B F).length < x ∧
    ((cap (cap C E) F).length : Int) ≤
        max 0 ((y:Int)+z+max ((k:Int)-x-y+1) ((cap B G).length : Int)-t) ∧
    (cap B G).length < x := by
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨hx,hd,h0,h1,ng,nf,gf,nr,rx,cg,cf,weak,h2,h3,gf',h4,h5⟩ := R11.guards base cc
  clear h0 h1 h2 h3 h4 h5 el lv hd
  have cost : (cap C B).length + (D B C E).length + ((cap E B).length - (x-1)) +
      ((cap C E).length - g.toNat) ≤ t := by omega
  obtain ⟨G,hg,gx,gd,gy,gz⟩ := chooseG av (nd en) (nd cn) cost
  clear cost cg
  have ⟨ag,bg,ex⟩ := tracePair bn cn en (un G hg).1 gx
  clear ex
  have d0 := disjoint gd
  have ug := sizes (U C B E) G
  have capg : ((cap C G).length : Int) ≤ (k:Int)-y-z+g := by omega
  have ⟨_,ql⟩ := forced un loc av hb hc hg yEq early base cc gx (by omega) (by omega)
  clear ug bg cl lu gf'
  have rr := cc.reserve
  have r1 : 3*(k:Int)-3*t-z+g-1 ≤ r := by rw [rr]; exact Int.le_max_right _ _
  have qg : (cap B G).length < x := by omega
  let r' := max ((k:Int)-x-y+1) ((cap B G).length : Int)
  let f' := max 0 ((y:Int)+z+r'-t)
  have rd : (k:Int)-x-y+1 ≤ r' := Int.le_max_left _ _
  have rq : ((cap B G).length:Int) ≤ r' := Int.le_max_right _ _
  have rl : r' ≤ r := by unfold r'; omega
  have fl : f' ≤ f := by have := cc.second; unfold f'; omega
  have f1 : (y:Int)+z+r'-t ≤ f' := Int.le_max_right _ _
  have f0 : 0 ≤ f' := Int.le_max_left _ _
  clear rr capg ql r1 gy
  have yroom : (cap (cap E B) G).length + ((x:Int)-r').toNat ≤ (cap E B).length := by omega
  clear d0 ag
  have zroom : (cap (cap C E) G).length + f'.toNat ≤ (cap C E).length := by omega
  have cost' : (cap C B).length + ((cap E B).length - ((x:Int)-r').toNat) +
      ((cap C E).length - f'.toNat) ≤ t := by omega
  obtain ⟨F,hf,fx,fy,fz,af,bf⟩ := chooseF av (nd en) (nd cn) yroom zroom cost'
  clear cost' zroom yroom cf gf nr
  have df := sizes (D B C E) F
  have q := trace bn en fx
  have j : ((cap (cap C E) F).length : Int) ≤ f' := by omega
  exact ⟨G,hg,F,hf,gx,gd,by omega,fx,fy,fz,by omega,by omega,j,qg⟩

#print axioms twoRefined
end Hyper.Round11

-- ===== Last.lean =====
/-
Erdős 644 I. [verified] Selecting a sixth edge and charging the last query.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 3000000
namespace Hyper.Round11
open Select
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {t a0 : Nat} {B C E F G W : List α}

/-- W misses the active traces in Z, all of Y and U, and all but at most a0 points of X. -/
theorem chooseW (av : Avoid H t) (cn : C.Nodup)
    (cost : (cap E B).length + (U C B E).length + (cap (cap C E) F).length +
      (cap (cap C E) G).length + ((cap C B).length - a0) ≤ t) :
    ∃ W ∈ H, Miss (cap E B) W ∧ Miss (U C B E) W ∧ Miss (cap (cap C E) F) W ∧
      Miss (cap (cap C E) G) W ∧ (cap (cap C B) W).length ≤ a0 := by
  obtain ⟨W,hw,m⟩ := av (cap E B ++ U C B E ++ cap (cap C E) F ++ cap (cap C E) G ++
      (cap C B).take ((cap C B).length-a0))
      (by simp only [List.length_append,List.length_take]; omega)
  have p : Miss ((cap C B).take ((cap C B).length-a0)) W := fun a ha => m a (by simp [ha])
  have a := boundTrace (nd cn) (by omega) p
  exact ⟨W,hw,fun a ha => m a (by simp only [List.mem_append]; grind),
    fun a ha => m a (by simp only [List.mem_append]; grind),
    fun a ha => m a (by simp only [List.mem_append]; grind),
    fun a ha => m a (by simp only [List.mem_append]; grind),by omega⟩

/-- Each point of a covering pair belongs to X, VFG, ZG or DFW. -/
private theorem active {p q : α} (good : Miss (cap C E) B)
    (fx : Miss (cap C B) F) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (fy : Miss (cap (cap E B) G) F) (fz : Miss (cap (cap C E) G) F)
    (wy : Miss (cap E B) W) (wu : Miss (U C B E) W)
    (wf : Miss (cap (cap C E) F) W) (wg : Miss (cap (cap C E) G) W)
    (b : p ∈ B ∨ q ∈ B) (c : p ∈ C ∨ q ∈ C) (e : p ∈ E ∨ q ∈ E)
    (f : p ∈ F ∨ q ∈ F) (g : p ∈ G ∨ q ∈ G) (w : p ∈ W ∨ q ∈ W) :
    p ∈ cap C B ++ cap (cap (V E B C) F) G ++ cap (cap C E) G ++ cap (cap (D B C E) F) W := by
  have p1 := good p
  have p2 := fx p
  have p3 := gx p
  have p4 := gd p
  have p5 := fy p
  have p6 := fz p
  have p7 := wy p
  have p8 := wu p
  have p9 := wf p
  have p10 := wg p
  have q1 := good q
  have q2 := fx q
  have q3 := gx q
  have q4 := gd q
  have q5 := fy q
  have q6 := fz q
  have q7 := wy q
  have q8 := wu q
  have q9 := wf q
  have q10 := wg q
  clear good fx gx gd fy fz wy wu wf wg
  simp only [inc,indf,D,U,V,List.mem_append] at *
  grind

theorem dBound (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hf : F ∈ H) (hg : G ∈ H) (hw : W ∈ H)
    (good : Miss (cap C E) B)
    (fx : Miss (cap C B) F) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (fy : Miss (cap (cap E B) G) F) (fz : Miss (cap (cap C E) G) F)
    (wy : Miss (cap E B) W) (wu : Miss (U C B E) W)
    (wf : Miss (cap (cap C E) F) W) (wg : Miss (cap (cap C E) G) W) :
    t < (cap C B).length + (cap (cap (V E B C) F) G).length +
      (cap (cap C E) G).length + (cap (cap (D B C E) F) W).length := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨J,hj,m⟩ := av (cap C B ++ cap (cap (V E B C) F) G ++ cap (cap C E) G ++
      cap (cap (D B C E) F) W) (by simpa only [List.length_append])
  obtain ⟨p,q,hit⟩ := liftLocal loc [B,C,E,F,G,W,J] (by simp [hb,hc,he,hf,hg,hw,hj])
    (by simp) (by simp)
  have b := hit B (by simp)
  have c := hit C (by simp)
  have e := hit E (by simp)
  have f := hit F (by simp)
  have g := hit G (by simp)
  have w := hit W (by simp)
  rcases hit J (by simp) with u | v
  · exact m p (active good fx gx gd fy fz wy wu wf wg b c e f g w) u
  · exact m q (active good fx gx gd fy fz wy wu wf wg b.symm c.symm e.symm f.symm g.symm w.symm) v

#print axioms chooseW
#print axioms dBound
end Hyper.Round11

-- ===== UnionBound.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Four block cover with the full parity allowance of one point. -/
set_option maxHeartbeats 5000000
namespace Hyper.Pack7
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {k t : Nat} {U V W : List α}

omit [DecidableEq α] in
private theorem splitPool (L : List α) :
    ∃ A B : List α, 2*A.length ≤ L.length ∧ 2*B.length ≤ L.length+1 ∧
    ∀ p ∈ L, p ∈ A ∨ p ∈ B := by
  refine ⟨L.take (L.length/2), L.drop (L.length/2), ?_, ?_, ?_⟩
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega
  · intro p hp
    apply List.mem_append.mp
    rwa [List.take_append_drop]

/-- The equation is sharp for the pooled rounding rule. One unit of additive slack
is needed in the peak even when the total union size is even. -/
theorem unionBound (uni : Uniform H k) (loc : LocalSets H 7)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (good : Miss (cap U V) W)
    (bad : ¬ TauLE H t) :
    (cap U V).length + (cap U W).length + (cap V W).length + 2*t ≤ 3*k+1 := by
  apply Classical.byContradiction
  intro h
  have av := avoid_of_not (fun b : Bound H t => bad (liftBound b))
  obtain ⟨du,lu⟩ := uni U hu
  obtain ⟨dv,lv⟩ := uni V hv
  obtain ⟨dw,lw⟩ := uni W hw
  have ts := tripleSizes du dv dw good
  obtain ⟨A,A',ha,ha',sa⟩ := splitPool (cap V W ++ one V U W)
  obtain ⟨B,B',hb,hb',sb⟩ := splitPool (cap U W ++ one W U V)
  obtain ⟨C,C',hc,hc',sc⟩ := splitPool (cap U V ++ one U V W)
  simp only [List.length_append] at ha ha' hb hb' hc hc'
  obtain ⟨J,hj,mj⟩ := av (A ++ B ++ C) (by simp only [List.length_append]; omega)
  obtain ⟨K,hk,mk⟩ := av (A ++ B' ++ C') (by simp only [List.length_append]; omega)
  obtain ⟨L,hl,ml⟩ := av (A' ++ B ++ C') (by simp only [List.length_append]; omega)
  obtain ⟨M,hm,mm⟩ := av (A' ++ B' ++ C) (by simp only [List.length_append]; omega)
  obtain ⟨p,q,hit⟩ := liftLocal loc [U,V,W,J,K,L,M]
    (by simp [hu,hv,hw,hj,hk,hl,hm]) (by simp) (by simp)
  have cov : (p ∈ A ++ B ++ C ∧ q ∈ A ++ B ++ C) ∨
      (p ∈ A ++ B' ++ C' ∧ q ∈ A ++ B' ++ C') ∨
      (p ∈ A' ++ B ++ C' ∧ q ∈ A' ++ B ++ C') ∨
      (p ∈ A' ++ B' ++ C ∧ q ∈ A' ++ B' ++ C) := by
    have h1 := hit U (by simp)
    have h2 := hit V (by simp)
    have h3 := hit W (by simp)
    have p0 := good p
    have q0 := good q
    have p1 := sa p
    have p2 := sb p
    have p3 := sc p
    have q1 := sa q
    have q2 := sb q
    have q3 := sc q
    simp only [List.mem_append, inc, lone] at p0 q0 p1 p2 p3 q1 q2 q3 ⊢
    grind
  have e1 := hit J (by simp)
  have e2 := hit K (by simp)
  have e3 := hit L (by simp)
  have e4 := hit M (by simp)
  unfold Miss at mj mk ml mm
  grind
#print axioms unionBound
end Hyper.Pack7

-- ===== FiveG.lean =====
/-
Erdős 644 I. A five-anchor cover with an extra adaptive edge.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace Hyper.Round11
open Select
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {t : Nat} {B C E G W : List α}

private theorem coverG (good : Miss (cap C E) B) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (wy : Miss (cap E B) W) (wu : Miss (U C B E) W) (wj : Miss (cap (cap C E) G) W)
    {J K : List α} (split : ∀ u ∈ cap (D B C E) W, u ∈ J ∨ u ∈ K)
    {p q : α} (b : p ∈ B ∨ q ∈ B) (c : p ∈ C ∨ q ∈ C) (d : p ∈ E ∨ q ∈ E)
    (f : p ∈ G ∨ q ∈ G) (w : p ∈ W ∨ q ∈ W) :
    let L := cap C B ++ cap (V E B C) G ++ cap (cap C E) G ++ J
    let R := cap (cap C B) W ++ cap (cap E B) G ++ cap (cap C E) G ++ cap (cap C E) W ++ K
    (p ∈ L ∧ q ∈ L) ∨ (p ∈ R ∧ q ∈ R) := by
  have h₁ := good p
  have h₂ := good q
  have h₃ := gx p
  have h₄ := gx q
  have h₅ := wy p
  have h₆ := wy q
  have h₇ := wu p
  have h₈ := wu q
  have h₉ := wj p
  have h₁₀ := wj q
  have h₁₁ := split p
  have h₁₂ := split q
  have h₁₃ := gd p
  have h₁₄ := gd q
  clear good gx gd wy wu wj split
  simp only [List.mem_append,inc,indf,U,V,D] at *
  grind

theorem fiveG (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H) (hw : W ∈ H)
    (good : Miss (cap C E) B) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (wy : Miss (cap E B) W) (wu : Miss (U C B E) W) (wj : Miss (cap (cap C E) G) W)
    (l : (cap C B).length + (cap (V E B C) G).length + (cap (cap C E) G).length ≤ t)
    (r : (cap (cap C B) W).length + (cap (cap E B) G).length + (cap (cap C E) G).length +
        (cap (cap C E) W).length ≤ t)
    (total : (cap C B).length + (cap (V E B C) G).length + (cap (cap C E) G).length +
        ((cap (cap C B) W).length + (cap (cap E B) G).length + (cap (cap C E) G).length +
        (cap (cap C E) W).length) + (cap (D B C E) W).length ≤ 2*t) : False := by
  let L := cap C B ++ cap (V E B C) G ++ cap (cap C E) G
  let R := cap (cap C B) W ++ cap (cap E B) G ++ cap (cap C E) G ++ cap (cap C E) W
  let Z := cap (D B C E) W
  let J := Z.take (t-L.length)
  let K := Z.drop (t-L.length)
  have split : ∀ u ∈ Z, u ∈ J ∨ u ∈ K := by
    intro u hu
    apply List.mem_append.mp
    simpa only [J,K,List.take_append_drop] using hu
  obtain ⟨A,hA,mA⟩ := av (L++J)
    (by simp only [J,List.length_append,List.length_take,L]; omega)
  obtain ⟨P,hP,mP⟩ := av (R++K)
    (by simp only [K,List.length_append,List.length_drop,R,L,Z]; omega)
  obtain ⟨p,q,hit⟩ := liftLocal loc [B,C,E,G,W,A,P] (by simp [hb,hc,he,hg,hw,hA,hP]) (by simp) (by simp)
  have pair : (p ∈ L++J ∧ q ∈ L++J) ∨ (p ∈ R++K ∧ q ∈ R++K) :=
    coverG good gx gd wy wu wj split (hit B (by simp)) (hit C (by simp))
      (hit E (by simp)) (hit G (by simp)) (hit W (by simp))
  rcases pair with ⟨u,v⟩ | ⟨u,v⟩
  · exact (hit A (by simp)).elim (mA p u) (mA q v)
  · exact (hit P (by simp)).elim (mP p u) (mP q v)

#print axioms fiveG

end Hyper.Round11

-- ===== FiveH.lean =====
/-
Erdős 644 I. A five-anchor cover with an extra adaptive edge.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace Hyper.Round11
open Select
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {t : Nat} {B C E F W : List α}

private theorem coverH (good : Miss (cap C E) B) (fx : Miss (cap C B) F)
    (wy : Miss (cap E B) W) (wu : Miss (U C B E) W) (wj : Miss (cap (cap C E) F) W)
    {J K : List α} (split : ∀ u ∈ cap (diff (D B C E) F) W, u ∈ J ∨ u ∈ K)
    {p q : α} (b : p ∈ B ∨ q ∈ B) (c : p ∈ C ∨ q ∈ C) (d : p ∈ E ∨ q ∈ E)
    (f : p ∈ F ∨ q ∈ F) (w : p ∈ W ∨ q ∈ W) :
    let L := cap C B ++ cap (V E B C) F ++ cap (cap C E) F ++ J
    let R := cap (cap C B) W ++ cap (cap E B) F ++ cap C E ++ cap (D B C E) F ++ K
    (p ∈ L ∧ q ∈ L) ∨ (p ∈ R ∧ q ∈ R) := by
  have h₁ := good p
  have h₂ := good q
  have h₃ := fx p
  have h₄ := fx q
  have h₅ := wy p
  have h₆ := wy q
  have h₇ := wu p
  have h₈ := wu q
  have h₉ := wj p
  have h₁₀ := wj q
  have h₁₁ := split p
  have h₁₂ := split q
  clear good fx wy wu wj split
  simp only [List.mem_append,inc,indf,U,V,D] at *
  grind

theorem fiveH (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hf : F ∈ H) (hw : W ∈ H)
    (good : Miss (cap C E) B) (fx : Miss (cap C B) F)
    (wy : Miss (cap E B) W) (wu : Miss (U C B E) W) (wj : Miss (cap (cap C E) F) W)
    (l : (cap C B).length + (cap (V E B C) F).length + (cap (cap C E) F).length ≤ t)
    (r : (cap (cap C B) W).length + (cap (cap E B) F).length + (cap C E).length +
        (cap (D B C E) F).length ≤ t)
    (total : (cap C B).length + (cap (V E B C) F).length + (cap (cap C E) F).length +
        ((cap (cap C B) W).length + (cap (cap E B) F).length + (cap C E).length +
        (cap (D B C E) F).length) + (cap (diff (D B C E) F) W).length ≤ 2*t) : False := by
  let L := cap C B ++ cap (V E B C) F ++ cap (cap C E) F
  let R := cap (cap C B) W ++ cap (cap E B) F ++ cap C E ++ cap (D B C E) F
  let Z := cap (diff (D B C E) F) W
  let J := Z.take (t-L.length)
  let K := Z.drop (t-L.length)
  have split : ∀ u ∈ Z, u ∈ J ∨ u ∈ K := by
    intro u hu
    apply List.mem_append.mp
    simpa only [J,K,List.take_append_drop] using hu
  obtain ⟨A,hA,mA⟩ := av (L++J)
    (by simp only [J,List.length_append,List.length_take,L]; omega)
  obtain ⟨P,hP,mP⟩ := av (R++K)
    (by simp only [K,List.length_append,List.length_drop,R,L,Z]; omega)
  obtain ⟨p,q,hit⟩ := liftLocal loc [B,C,E,F,W,A,P] (by simp [hb,hc,he,hf,hw,hA,hP]) (by simp) (by simp)
  have pair : (p ∈ L++J ∧ q ∈ L++J) ∨ (p ∈ R++K ∧ q ∈ R++K) :=
    coverH good fx wy wu wj split (hit B (by simp)) (hit C (by simp))
      (hit E (by simp)) (hit F (by simp)) (hit W (by simp))
  rcases pair with ⟨u,v⟩ | ⟨u,v⟩
  · exact (hit A (by simp)).elim (mA p u) (mA q v)
  · exact (hit P (by simp)).elim (mP p u) (mP q v)

#print axioms fiveH

variable {k : Nat}

theorem traceH (un : Uniform H k) (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (_hw : W ∈ H) (good : Miss (cap C E) B)
    (wy : Miss (cap E B) W) (wu : Miss (U C B E) W) :
    (cap B W).length = (cap (cap C B) W).length + (cap (cap (D B C E) F) W).length +
        (cap (diff (D B C E) F) W).length ∧
    (cap C W).length = (cap (cap C B) W).length + (cap (cap C E) W).length ∧
    (cap E W).length = (cap (V E B C) W).length + (cap (cap C E) W).length := by
  have bd := (un B hb).1
  have cd := (un C hc).1
  have ed := (un E he).1
  have b := trace bd cd wy
  have e := trace ed cd (swap wy)
  have db : D B E C = D B C E := by
    simp only [D,diff,List.filter_filter]
    apply List.filter_congr
    intro x _
    simp [Bool.and_comm]
  rw [db] at b
  have s := sizes (cap (D B C E) W) F
  have df : cap (cap (D B C E) W) F = cap (cap (D B C E) F) W := by
    simp only [cap,List.filter_filter]
    apply List.filter_congr
    intro x _
    simp [Bool.and_comm]
  have dm : diff (cap (D B C E) W) F = cap (diff (D B C E) F) W := by
    simp only [cap,diff,List.filter_filter]
    apply List.filter_congr
    intro x _
    simp [Bool.and_comm,Bool.and_assoc,Bool.and_left_comm]
  rw [df,dm] at s
  have c := sizes (cap C W) B
  have bx : cap (cap C W) B = cap (cap C B) W := by
    simp only [cap,List.filter_filter]
    apply List.filter_congr
    intro x _
    simp [Bool.and_comm]
  have ez : diff (cap C W) B = cap (cap C E) W := by
    simp only [cap,diff,List.filter_filter]
    apply List.filter_congr
    intro x hx
    have n := good x
    have o := wu x
    simp only [inc,U,indf] at n o
    by_cases w : x ∈ W
    · have h : x ∉ B ↔ x ∈ E := by grind
      simp [w,h]
    · simp [w]
  rw [bx,ez] at c
  unfold V
  unfold D at e
  omega

#print axioms traceH
end Hyper.Round11

-- ===== CoverH.lean =====
/-
Erdős 644 I. Four anchors B,E,C,W and support 4386.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 3000000
namespace Hyper.CoverH
open Hyper.Select Extraction
variable {α : Type} [DecidableEq α] {H : List (List α)}
    {B C E W : List α} {k t : Nat}

def A (C B W : List α) (p : α) := p ∈ cap (cap C B) W
def J (C E W : List α) (p : α) := p ∈ cap (cap C E) W
def K (B C E W : List α) (p : α) := p ∈ diff (cap C B) W ∨ p ∈ D B C E
def N (E B C W : List α) (p : α) := p ∈ diff (cap C E) W ∨ p ∈ cap (V E B C) W

structure Parts (α : Type) where
  Y1 : α → Prop
  Y6 : α → Prop
  N5 : α → Prop
  N6 : α → Prop
  V1 : α → Prop
  V2 : α → Prop

def Split (B C E W : List α) (s : Parts α) (p : α) : Prop :=
  (p ∈ cap E B → s.Y1 p ∨ s.Y6 p) ∧
  (N E B C W p → s.N5 p ∨ s.N6 p) ∧
  (p ∈ diff (V E B C) W → s.V1 p ∨ s.V2 p)

def L1 (B C E W : List α) (s : Parts α) (p : α) : Prop :=
  A C B W p ∨ J C E W p ∨ s.Y1 p ∨ s.N5 p ∨ s.V1 p

def L2 (B C W : List α) (s : Parts α) (p : α) : Prop :=
  A C B W p ∨ s.Y6 p ∨ s.N6 p ∨ s.V2 p

def L4 (B C E W : List α) (s : Parts α) (p : α) : Prop :=
  K B C E W p ∨ J C E W p ∨ s.Y6 p ∨ N E B C W p

theorem masks {p q : α} {s : Parts α}
    (good : Miss (cap C E) B) (wy : Miss (cap E B) W) (wu : Miss (U C B E) W)
    (sp : Split B C E W s p) (sq : Split B C E W s q)
    (bh : p ∈ B ∨ q ∈ B) (ch : p ∈ C ∨ q ∈ C)
    (eh : p ∈ E ∨ q ∈ E) (wh : p ∈ W ∨ q ∈ W) :
    (L1 B C E W s p ∧ L1 B C E W s q) ∨ (L2 B C W s p ∧ L2 B C W s q) ∨
    (L4 B C E W s p ∧ L4 B C E W s q) := by
  have gp := good p
  have gq := good q
  have yp := wy p
  have yq := wy q
  have up := wu p
  have uq := wu q
  clear good wy wu
  simp only [Split,L1,L2,L4,A,J,K,N,U,V,D,inc,indf] at *
  grind

omit [DecidableEq α] in
theorem sizeOfList (L : List α) : Small (fun p => p ∈ L) L.length :=
  ⟨L,Int.le_refl _,fun _ h => h⟩

theorem close {x z a b c T Q L : Int}
    (un : Uniform H k) (loc : LocalSets H 7)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hw : W ∈ H)
    (good : Miss (cap C E) B) (wy : Miss (cap E B) W) (wu : Miss (U C B E) W)
    (xEq : ((cap E B).length : Int)=x)
    (zEq : ((cap C E).length : Int)=z)
    (aEq : ((cap (cap C B) W).length : Int)=a)
    (bEq : ((cap (V E B C) W).length : Int)=b)
    (cEq : ((cap (cap C E) W).length : Int)=c)
    (T0 : 0 ≤ T) (T1 : T ≤ x)
    (Q0 : 0 ≤ Q) (Q1 : Q ≤ z-c+b)
    (L0 : 0 ≤ L) (L1' : L ≤ (k:Int)-x-z-b)
    (load1 : a+c+T+Q+L ≤ t) (load2 : (k:Int)+a-c-T-Q-L ≤ t)
    (load4 : (k:Int)+z-a+b-T ≤ t) :
    TauLE H t := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨db,_,ve⟩ := basic bn cn en good
  have xx := sizes (cap C B) W
  have zz := sizes (cap C E) W
  have vv := sizes (V E B C) W
  have sA : Small (A C B W) a := (sizeOfList _).weaken (by omega)
  have sJ : Small (J C E W) c := (sizeOfList _).weaken (by omega)
  have sK : Small (K B C E W) ((k:Int)-x-a) :=
    ((sizeOfList (diff (cap C B) W)).add (sizeOfList (D B C E))).weaken (by omega)
  have sN : Small (N E B C W) (z-c+b) :=
    ((sizeOfList (diff (cap C E) W)).add (sizeOfList (cap (V E B C) W))).weaken (by omega)
  obtain ⟨Y1,Y6,y1,y6,sy⟩ := (sizeOfList (cap E B)).two T0 (show 0 ≤ x-T by omega) (by omega)
  obtain ⟨N5,N6,n5,n6,sn⟩ := sN.two Q0 (show 0 ≤ z-c+b-Q by omega) (by omega)
  obtain ⟨V1,V2,v1,v2,sv⟩ := (sizeOfList (diff (V E B C) W)).two L0
    (show 0 ≤ (k:Int)-x-z-b-L by omega) (by omega)
  let s : Parts α := ⟨Y1,Y6,N5,N6,V1,V2⟩
  have sp : ∀ p, Split B C E W s p := fun p => ⟨sy p,sn p,sv p⟩
  have h1 : Small (L1 B C E W s) t := (sA.add (sJ.add (y1.add (n5.add v1)))).weaken (by omega)
  have h2 : Small (L2 B C W s) t := (sA.add (y6.add (n6.add v2))).weaken (by omega)
  have h4 : Small (L4 B C E W s) t := (sK.add (sJ.add (y6.add sN))).weaken (by omega)
  obtain ⟨P,hP,mP⟩ := Extraction.avoid neg h1
  obtain ⟨R,hR,mR⟩ := Extraction.avoid neg h2
  obtain ⟨S,hS,mS⟩ := Extraction.avoid neg h4
  have base (X : List α) (h : X ∈ H) : Member H (fun p => p ∈ X) := ⟨X,h,fun _ => Iff.rfl⟩
  obtain ⟨p,q,bh,ch,eh,wh,p1,p2,p4⟩ :=
    Extraction.seven loc (base B hb) (base C hc) (base E he) (base W hw) hP hR hS
  rcases masks good wy wu (sp p) (sp q) bh ch eh wh with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
  · exact p1.elim (mP p l) (mP q r)
  · exact p2.elim (mR p l) (mR q r)
  · exact p4.elim (mS p l) (mS q r)

#print axioms masks
#print axioms close
end Hyper.CoverH

-- ===== Response.lean =====
/- [verified] The final response and three competing covers.
Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace Hyper.Round11
open Select Pack7
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat} {g r f : Int}

theorem respond (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (bad : ¬TauLE H t) (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hf : F ∈ H) (hg : G ∈ H)
    (good : Miss (cap C E) B)
    (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (gz : ((cap (cap C E) G).length : Int) ≤ g)
    (fx : Miss (cap C B) F) (fy : Miss (cap (cap E B) G) F) (fz : Miss (cap (cap C E) G) F)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (hard : R11.Hard k t x y z g r f (cap B F).length (cap (cap E B) F).length
     (cap (cap C E) F).length (cap (V E B C) F).length (cap B G).length) : False := by
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨m0,my,five1,five2,_⟩ := R11.budget hard
  let M := (x:Int)+k-z+(cap (cap C E) F).length+g-t
  obtain ⟨W,hw,wy,wu,wf,wg,ma⟩ := chooseW (B:=B) (E:=E) (G:=G) (F:=F) (a0:=M.toNat)
    av cn (by unfold M; omega)
  have upper : ((cap (cap C B) W).length : Int) ≤ (x:Int)+k-z+(cap (cap C E) F).length+g-t := by
    clear bl cl el ld lu lv five1 five2 gz xEq yEq zEq
    unfold M at ma
    omega
  clear ma my m0
  have dl := dBound loc av hb hc he hf hg hw good fx gx gd fy fz wy wu wf wg
  obtain ⟨bw,_,ew⟩ := traceH (F:=F) un hb hc he hw good wy wu
  have eq3 := unionBound un loc he hb hw wy bad
  have i1 := trace bn en fx
  have df := sizes (D B C E) F
  have vf := sizes (V E B C) F
  have vg := sizes (V E B C) G
  have vfg := sizes (cap (V E B C) F) G
  have vw := sizes (V E B C) W
  have zw := sizes (cap C E) W
  have dw := sizes (cap (D B C E) F) W
  have dw' := sizes (diff (D B C E) F) W
  have h1 := fiveH loc av hb hc he hf hw good fx wy wu wf
    (by clear bl cl el ld lu lv five2 gz xEq zEq dl bw ew eq3 i1 df vf vg vfg vw zw dw dw' upper; omega) (by clear bl cl el ld lu lv five1 gz xEq yEq dl bw ew eq3 df vf vg vfg vw zw dw dw'; omega)
  have last : R11.Last k t x y z g r f (cap B F).length (cap (cap E B) F).length
      (cap (cap C E) F).length (cap (V E B C) F).length (cap B G).length
      (cap (cap C B) W).length (cap (V E B C) W).length (cap (cap C E) W).length
      (cap (cap (D B C E) F) W).length (cap (diff (D B C E) F) W).length := by
    refine ⟨hard,by omega,upper,by omega,?_,by omega,?_,?_,?_,?_,?_,?_⟩
    · clear bl cl ld lu five1 five2 gz yEq dl bw ew eq3 i1 df vf vg vfg zw dw dw' upper h1; omega
    · clear bl cl el ld lu lv five1 five2 gz xEq yEq dl bw ew eq3 i1 df vf vg vfg vw dw dw' upper h1; omega
    · clear bl cl el ld lu lv five1 five2 gz xEq yEq zEq dl bw ew eq3 df vf vg vfg vw zw dw' upper h1; omega
    · clear cl el lu lv five1 five2 gz zEq dl bw ew eq3 vf vg vfg vw zw dw upper h1; omega
    · clear bl cl ld lu five1 five2 bw ew eq3 i1 df vg vw zw dw dw' upper h1; omega
    · clear bl cl el ld lu lv five1 five2 gz xEq dl bw ew eq3 df vf vg vfg vw zw dw dw' upper; apply Int.lt_of_not_ge; intro hhh; apply h1; omega
    · clear bl cl el ld lu lv five1 five2 gz yEq zEq dl i1 df vf vg vfg vw zw dw dw' upper h1; omega
  clear h1 i1 df vf vfg vw zw dw dw' dl ew eq3 upper five1 five2
  by_cases which : (k:Int)+z-(cap (cap C B) W).length+(cap (V E B C) W).length ≤ (t:Int)+x
  · obtain ⟨T,Q,L,hs,ht,hq,hn,hl,hm,h2,h3,h4⟩ := R11.splitFinal last which
    apply bad
    exact CoverH.close un loc hb hc he hw good wy wu (congrArg Int.ofNat xEq)
      (congrArg Int.ofNat zEq) rfl rfl rfl hs ht hq hn hl hm h2 h3 h4
  · obtain ⟨_,_,right,total⟩ := R11.endBounds last
    have tot := total (Int.lt_of_not_ge which)
    have guards := (R11.guards hard.B hard.C).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have i2 := trace bn en gx
    have i3 := trace (C:=E) bn cn wy
    have db : D B E C = D B C E := by
      simp only [D,diff,List.filter_filter]
      apply List.filter_congr
      intro x _
      simp [Bool.and_comm]
    rw [db] at i3
    exact fiveG loc av hb hc he hg hw good gx gd wy wu wg (by omega) (by omega) (by omega)
#print axioms respond
end Hyper.Round11

-- ===== Rank.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Unrestricted finite-family upper bound for Erdős #644, Part I.
-/
set_option maxHeartbeats 650000
namespace Hyper.Round11
open Select Pack7
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat} {g r f : Int}

theorem close (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Early H x y) (base : R11.Base k t x y z)
    (cc : R11.Choice k t x y z g r f) (bad : ¬TauLE H t) : False := by
  obtain ⟨G,hg,F,hf,gx,gd,gz,fx,fy,fz,jf,qx,extraRule,qh⟩ :=
    twoRefined un loc av hb hc he good xEq yEq zEq early base cc
  clear extraRule
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨fn,fl⟩ := un F hf
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨i1,i2,i3⟩ := tracePair bn cn en fn fx
  have df := sizes (D B C E) F
  have uf := sizes (U C B E) F
  have vf := sizes (V E B C) F
  have capf : ((cap C F).length : Int) ≤ (k:Int)-y-z+((cap (cap C E) F).length : Int) := by omega
  obtain ⟨xp,qs⟩ := forced un loc av hb hc hf yEq early base cc fx (by omega) qx
  have ov : ((cap (V E B C) F).length : Int) ≤ (k:Int)-x-z := by omega

  have ug := sizes (U C B E) G
  have gt := (tracePair bn cn en (un G hg).1 gx).2.1
  have capg : ((cap C G).length : Int) ≤ (k:Int)-y-z+g := by omega
  have gf := (R11.guards base cc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,hs⟩ := forced un loc av hb hc hg yEq early base cc gx (by omega) qh
  have shq : ((cap B F).length : Int) ≤ 3*(k:Int)-3*t-z+(cap (cap C E) F).length-1 := by omega
  have shb : ((cap B G).length : Int) ≤ 3*(k:Int)-3*t-z+g-1 := by omega
  have capfv : ((cap B F).length : Int)+(cap (V E B C) F).length+x ≤ k := by omega
  clear uf vf ug gt i2 i3 capf capg qh xp qs hs
  have lft := (R11.guards base cc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rht := (R11.guards base cc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ng := (R11.guards base cc).2.2.2.2.1
  obtain ⟨b0,c0,e0,f0,g0⟩ := selectedMembers hb hc he hf hg
  obtain ⟨v5,v4,miss⟩ := selectedValid good fx gx gd fy fz
  obtain ⟨X,Y,Z,U0,_,O,J,GZ,Q,N,D0⟩ := selectedSmall B C E F G
  have h5 : ¬(g=0 ∨ (x:Int)+y+(k-x-z:Int)+(k-y-z:Int)+2*g+(cap (cap C E) F).length+
        (cap B F).length-(cap (cap E B) F).length ≤ 2*(t:Int)) := by
    intro hh
    apply bad
    exact Extraction.five (s:=cells B C E F G) loc b0 c0 e0 f0 g0 v5 miss
      X Y O U0 J (GZ.weaken gz) D0 (by omega) (by omega) (by omega)
  have g0' : g ≠ 0 := fun hg0 => h5 (.inl hg0)
  have h5' := Int.lt_of_not_ge (fun hn => h5 (.inr hn))
  clear h5
  have ⟨e1,e3,e4⟩ := R11.auxBound base cc g0'
  have h4 : (3:Int)*t < 2*(k:Int)+(cap (cap E B) F).length+2*(cap (cap C E) F).length+
      (cap (V E B C) F).length := by
    apply Int.lt_of_not_ge
    intro hh
    have yl : (0:Int) ≤ y := by omega
    obtain ⟨a,ha,ay,l1,l2,l3,tot⟩ := Route.simple (q:=(cap B F).length)
      (i:=(cap (cap E B) F).length) (j:=(cap (cap C E) F).length)
      yl ng (by omega) jf rht e3 ov (by omega) (by omega) hh
    apply bad
    exact Extraction.four (s:=cells B C E F G) loc b0 c0 e0 f0 v4
      X Y Z U0 O J Q N ha (by omega) (by omega) (by omega) (by omega) (by omega)
  apply respond (r:=r) (f:=f) un loc av bad hb hc he hf hg good gx gd gz fx fy fz xEq yEq zEq
  exact ⟨base, cc, g0', jf, by omega, ov, capfv, shq, shb, h5', h4⟩

theorem rounding (hk : 3 ≤ k) :
    let t := (59*k+69+2*(k%2))/70
    (6*t ≥ 5*k+2 ∨ (k=7 ∧ t=6) ∨ (k=13 ∧ t=11)) ∧ t ≤ k ∧ 59*k ≤ 70*t ∧ (59*k+2 ≤ 70*t ∨ k%2=0) := by
  dsimp
  by_cases g : 70 ≤ k
  · omega
  have small : ∀ i : Fin 70, i.val ≥ 3 →
      (let t := (59*i.val+69+2*(i.val%2))/70
       (6*t ≥ 5*i.val+2 ∨ (i.val=7 ∧ t=6) ∨ (i.val=13 ∧ t=11)) ∧ t ≤ i.val ∧
       59*i.val ≤ 70*t ∧ (59*i.val+2 ≤ 70*t ∨ i.val%2=0)) := by decide
  exact small ⟨k,by omega⟩ hk

/-- For every finite family on any vertex type. No cardinality restriction on the ambient type. -/
theorem unrestricted (un : Uniform H k) (loc : LocalSets H 7) (hk : 2 ≤ k) :
    TauLE H ((59*k+69+2*(k%2))/70) := by
  by_cases lo : k ≤ 2
  · have ke : k = 2 := by omega
    subst k
    exact Tiny.small un loc (by decide) (by decide)
  let t := (59*k+69+2*(k%2))/70
  have large : 3 ≤ k := by omega
  obtain ⟨near,lim,goal⟩ := rounding large
  apply Classical.byContradiction
  intro bad
  have av : Avoid H t := avoid_of_not (fun h => bad (liftBound h))
  obtain ⟨C,hc,E,he,B,hb,good,early,inp⟩ := reduction un loc bad large near lim
  have base := R11.base inp (by
    refine ⟨by omega, ?_⟩
    rcases goal.2 with h|h
    · exact .inl (by omega)
    · exact .inr ⟨↑(k/2),by omega⟩)
  obtain ⟨g,r,f,cc⟩ := R11.existChoice k t (cap E B).length (cap C B).length (cap C E).length
  exact close un loc av hb hc he good rfl rfl rfl early base cc bad

theorem allRanks (un : Uniform H k) (loc : LocalSets H 7) (hk : 1 ≤ k) :
    TauLE H (max 2 ((59*k+69+2*(k%2))/70)) := by
  by_cases h : 2 ≤ k
  · have eq : max 2 ((59*k+69+2*(k%2))/70) = ((59*k+69+2*(k%2))/70) := by omega
    rw [eq]
    exact unrestricted un loc h
  · have eq : k = 1 := by omega
    subst k
    exact Tiny.small un loc hk (by decide)

#print unrestricted
#print axioms unrestricted
#print axioms allRanks
end Hyper.Round11

-- ===== Theorem.lean =====
/- [verified] Uniform family on an arbitrary universe. Keven Crick · kevencrick@icloud.com -/
namespace Hyper.Arbitrary
variable {α : Type} {H : (α → Prop) → Prop} {k : Nat}

theorem round11 (rank : Rank H k) (loc : Seven H) (hk : 2 ≤ k) :
    Transversal H ((59*k+69+2*(k%2))/70) := by
  classical
  exact transfer rank loc (fun _ un l => Round11.unrestricted un l hk)

theorem round11All (rank : Rank H k) (loc : Seven H) (hk : 1 ≤ k) :
    Transversal H (max 2 ((59*k+69+2*(k%2))/70)) := by
  classical
  exact transfer rank loc (fun _ un l => Round11.allRanks un l hk)
#print axioms round11
#print axioms round11All
end Hyper.Arbitrary



-- [verified] Definition-unfolded statement for review.
theorem erdos644_bound_59_70 {α : Type} {k : Nat} (hk : 2 ≤ k)
    (H : (α → Prop) → Prop)
    (rank : ∀ A, H A → ∃ L : List α, L.Nodup ∧ L.length = k ∧ ∀ p, A p ↔ p ∈ L)
    (local7 : ∀ e : Fin 7 → α → Prop, (∀ i, H (e i)) →
      ∃ p q : α, ∀ i, e i p ∨ e i q) :
    ∃ X : List α, X.Nodup ∧ 70 * X.length ≤ 59*k + 69 + 2*(k%2) ∧ ∀ A, H A → ∃ p ∈ X, A p := by
  obtain ⟨X,hx,len,hit⟩ := Hyper.Arbitrary.round11 rank local7 hk
  exact ⟨X,hx,by omega,hit⟩

#print erdos644_bound_59_70
#print axioms erdos644_bound_59_70

-- ===== reference/Exchange.lean =====
/- Erdős #644. Forbidden overlaps and the obstruction to small exchanges.
   Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 5000000
namespace Hyper.Pack7.Exchange
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {k t d : Nat} {A B C : List α}

private theorem smallTriple (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (near : 5*k ≤ 6*t)
    (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) (g : Miss (cap A B) C)
    (x : 2*(cap B C).length ≤ t) (_y : 2*(cap A C).length ≤ t)
    (z : 2*(cap A B).length ≤ t)
    (xy : (cap A C).length ≤ (cap B C).length)
    (yz : (cap A B).length ≤ (cap A C).length)
    (sum : (cap B C).length+(cap A C).length+(cap A B).length+t ≤ 2*k) :
    k + 2*(cap A C).length ≥ 2*t ∧
    (cap B C).length+(cap A C).length+2*k > (cap A B).length+3*t := by
  have mid : k + 2*(cap A C).length ≥ 2*t := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨L,hL,le,cov⟩ := middle un loc a b c g xy yz
    exact bad ⟨L,hL,by omega,cov⟩
  refine ⟨mid,?_⟩
  apply Classical.byContradiction
  intro no
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  apply no449 un (liftLocal loc) av a b c g
  apply Stability.fit449 <;> omega

theorem gap (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (near : 5*k ≤ 6*t) (lim : t ≤ k)
    (a : A ∈ H) (b : B ∈ H) :
    (cap A B).length + 2*t ≤ 2*k ∨ 2*t ≤ k + 2*(cap A B).length := by
  apply Classical.byContradiction
  intro no
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  obtain ⟨da,la⟩ := un A a
  obtain ⟨db,lb⟩ := un B b
  let n := (t-(cap A B).length)/2
  let m := t-(cap A B).length-n
  have s := sizes A B
  have w := sizes B A
  have p := inclen da db
  obtain ⟨C,c,miss⟩ := av (cap A B ++ (diff A B).take n ++ (diff B A).take m)
    (by simp only [List.length_append,List.length_take]; unfold m n; omega)
  have g : Miss (cap A B) C := fun i hi => miss i (by simp [hi])
  have e : Miss ((diff A B).take n) C := fun i hi => miss i (by simp [hi])
  have f : Miss ((diff B A).take m) C := fun i hi => miss i (by simp [hi])
  have u := boundTrace (A:=diff A B) (List.filter_sublist.nodup da) (by unfold n; omega) e
  have v := boundTrace (A:=diff B A) (List.filter_sublist.nodup db) (by unfold m n; omega) f
  rw [eraseFirst g] at u
  rw [eraseFirst (swap g)] at v
  unfold m n at v
  unfold n at u
  have q := inclen da (un C c).1
  have r := inclen db (un C c).1
  have j := turn g
  have l := turn j
  by_cases h1 : (cap A B).length ≤ (cap A C).length
  · by_cases h2 : (cap A C).length ≤ (cap B C).length
    · have := smallTriple un loc bad near a b c g (by omega) (by omega) (by omega) h2 h1 (by omega)
      omega
    by_cases h3 : (cap A B).length ≤ (cap B C).length
    · have := smallTriple un loc bad near b a c (swap g) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    have := smallTriple un loc bad near b c a l (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases h2 : (cap A B).length ≤ (cap B C).length
  · have := smallTriple un loc bad near a c b (swap j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases h3 : (cap A C).length ≤ (cap B C).length
  · have := smallTriple un loc bad near c a b j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have := smallTriple un loc bad near c b a (swap l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

inductive Walk (H : List (List α)) (d : Nat) (B : List α) : List α → Prop where
  | start (b : B ∈ H) : Walk H d B B
  | step {D E : List α} (w : Walk H d B D) (h : E ∈ H)
      (change : (diff E D).length ≤ d) : Walk H d B E

theorem growth (a : A.Nodup) (_c : C.Nodup) :
    (cap A C).length ≤ (cap A B).length + (diff C B).length := by
  have l := sizes (cap A C) B
  have dn : (cap A C).Nodup := List.filter_sublist.nodup a
  have p : (cap (cap A C) B).length ≤ (cap A B).length := by
    apply List.Nodup.length_le_of_subset (show (cap (cap A C) B).Nodup from List.filter_sublist.nodup dn)
    intro i hi
    simp only [inc] at *
    exact ⟨hi.1.1,hi.2⟩
  have q : (diff (cap A C) B).length ≤ (diff C B).length := by
    apply List.Nodup.length_le_of_subset (show (diff (cap A C) B).Nodup from List.filter_sublist.nodup dn)
    intro i hi
    simp only [inc,indf] at hi ⊢
    exact ⟨hi.1.2,hi.2⟩
  omega

theorem noCross (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (room : 5*k+2*d < 6*t) (lim : t ≤ k)
    (a : A ∈ H) (walk : Walk H d B C)
    (lo : (cap A B).length+2*t ≤ 2*k) : (cap A C).length+2*t ≤ 2*k := by
  induction walk with
  | start => exact lo
  | @step D E _ he change ih =>
    have p := growth (B:=D) (un A a).1 (un E he).1
    have q := gap un loc bad (by omega) lim a he
    omega

theorem connected (un : Uniform H k) (loc : LocalSets H 7)
    (room : 5*k+2*d < 6*t) (lim : t ≤ k)
    (links : ∀ B ∈ H, ∀ A ∈ H, Walk H d B A) : TauLE H t := by
  apply Classical.byContradiction
  intro bad
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  obtain ⟨A,a,_⟩ := av [] (by simp)
  obtain ⟨da,la⟩ := un A a
  obtain ⟨B,b,m⟩ := av (A.take t) (by simp;omega)
  have v := boundTrace da (by omega) m
  have g := noCross un loc bad room lim a (links B b A a) (by omega)
  have l : A.length ≤ (cap A A).length :=
    da.length_le_of_subset (fun _ h => inc.mpr ⟨h,h⟩)
  omega
#print axioms gap
#print axioms noCross
#print axioms connected
end Hyper.Pack7.Exchange
namespace Hyper.Pack7.Exchange
variable {α : Type} [DecidableEq α] {H : List (List α)}
variable {k t d : Nat} {C D R L M : List α}

/-- If an avoiding response R misses few points of a target M, then
    any label reachable in the low component has little mass on M. -/
theorem trace (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (room : 5*k+2*d < 6*t) (lim : t ≤ k)
    (r : R ∈ H) (path : Walk H d C D)
    (low : (cap R C).length + 2*t ≤ 2*k)
    (label : L ⊆ D) (nd : L.Nodup) :
    (cap L M).length + 2*t ≤ 2*k + (diff M R).length := by
  have cross := noCross un loc bad room lim r path low
  have dn : (cap L M).Nodup := List.filter_sublist.nodup nd
  have s := sizes (cap L M) R
  have h : (cap (cap L M) R).length ≤ (cap R D).length := by
    apply List.Nodup.length_le_of_subset (show (cap (cap L M) R).Nodup from List.filter_sublist.nodup dn)
    intro i hi
    simp only [inc] at hi ⊢
    exact ⟨hi.2,label hi.1.1⟩
  have u : (diff (cap L M) R).length ≤ (diff M R).length := by
    apply List.Nodup.length_le_of_subset (show (diff (cap L M) R).Nodup from List.filter_sublist.nodup dn)
    intro i hi
    simp only [indf,inc] at hi ⊢
    exact ⟨hi.1.2,hi.2⟩
  omega

/-- Direct obstruction for simultaneous movement of a whole sublabel.
    The vertices of L may be realized by any reached edge D. -/
theorem moved (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (room : 5*k+2*d < 6*t) (lim : t ≤ k)
    (r : R ∈ H) (path : Walk H d C D)
    (low : (cap R C).length + 2*t ≤ 2*k)
    (label : L ⊆ D) (nd : L.Nodup) (goal : L ⊆ M) :
    L.length + 2*t ≤ 2*k + (diff M R).length := by
  have h := trace (M:=M) un loc bad room lim r path low label nd
  have a : L.length ≤ (cap L M).length :=
    nd.length_le_of_subset (fun _ m => inc.mpr ⟨m,goal m⟩)
  omega
#print axioms trace
#print axioms moved
end Hyper.Pack7.Exchange

-- ===== proof/Pivot.lean =====
/- Four-edge cover for a pivot change in Erdős 644.
   Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 4000000
namespace Hyper.Pivot
open Extraction Hyper.CoverH
variable {α : Type} [DecidableEq α] {H : List (List α)} {k t : Nat}
variable {B E A W : List α}

def hit (B _E A W : List α) (p : α) :=
  p ∈ cap B A ∨ p ∈ diff (cap A W) B
def R1 (B E A W : List α) (L F : α → Prop) (p : α) :=
  L p ∨ hit B E A W p ∨ F p
def R2 (B E A W : List α) (M G : α → Prop) (p : α) :=
  M p ∨ p ∈ cap B A ∨ p ∈ diff (diff (cap A W) B) E ∨ G p
def R4 (B E A : List α) (M : α → Prop) (p : α) :=
  M p ∨ p ∈ diff (diff B E) A ∨ p ∈ cap E A

theorem masks {p q : α} {L M F G : α → Prop}
    (good : Miss (cap B E) A) (wy : Miss (cap B E) W)
    (sp : ∀ i, i ∈ cap B E → L i ∨ M i)
    (sq : ∀ i, i ∈ diff (diff E B) (cap A W) → F i ∨ G i)
    (bh : p ∈ B ∨ q ∈ B) (ah : p ∈ A ∨ q ∈ A)
    (eh : p ∈ E ∨ q ∈ E) (wh : p ∈ W ∨ q ∈ W) :
    (R1 B E A W L F p ∧ R1 B E A W L F q) ∨
    (R2 B E A W M G p ∧ R2 B E A W M G q) ∨
    (R4 B E A M p ∧ R4 B E A M q) := by
  have u := good p
  have v := good q
  have w := wy p
  have z := wy q
  have a := sp p
  have b := sp q
  have c := sq p
  have d := sq q
  clear good wy sp sq
  simp only [R1,R2,R4,hit,inc,indf] at *
  grind

theorem card (en : E.Nodup) (an : A.Nodup) :
    (diff (diff E B) (cap A W)).length + (diff (cap A W) B).length =
    (diff E B).length + (diff (diff (cap A W) B) E).length := by
  have s := sizes (diff E B) (cap A W)
  have u := sizes (diff (cap A W) B) E
  have a : (cap (diff E B) (cap A W)).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup en)
  have e : (cap (diff E B) (cap A W)).length = (cap E (diff (cap A W) B)).length := by
    apply Pack7.cardtrans a (List.filter_sublist.nodup en)
    intro x
    simp only [inc,indf]
    grind
  have d : (diff (cap A W) B).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup an)
  rw [inclen d en] at u
  omega

theorem cover (un : Uniform H k) (loc : LocalSets H 7)
    (hb : B ∈ H) (he : E ∈ H) (ha : A ∈ H) (hw : W ∈ H)
    (good : Miss (cap B E) A) (wy : Miss (cap B E) W)
    (base : k + (cap E A).length ≤ t + (cap B E).length + (cap B A).length)
    (pay : (cap B A).length + (diff (cap A W) B).length ≤ t)
    (total : k + (cap E A).length + (diff (cap A W) B).length ≤ 2*t)
    (split : k + 2*(cap B A).length + 2*(diff (diff (cap A W) B) E).length ≤ 2*t) :
    TauLE H t := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨en,el⟩ := un E he
  obtain ⟨an,al⟩ := un A ha
  have e := inclen bn en
  have b := sizes B E
  have c := sizes E B
  have u := sizes (diff B E) A
  rw [eraseFirst good] at u
  have m := card (B:=B) (A:=A) (W:=W) en an
  let l : Int := (cap B E).length
  let a : Int := (cap B A).length
  let v : Int := (cap E A).length
  let q : Int := (diff (cap A W) B).length
  let z : Int := (diff (diff (cap A W) B) E).length
  let i := min (min l ((t:Int)-k+l+a-v)) ((t:Int)-a-z)
  have i0 : 0 ≤ i := by unfold i l a v z; omega
  have il : i ≤ l := by unfold i; omega
  have eq : q + (diff (diff E B) (cap A W)).length = (k:Int)-l+z := by
    unfold q l z; omega
  have v1 : l-i+a+q ≤ t := by unfold i l a q v z; have := sizes (diff (cap A W) B) E; omega
  have v4 : i+(diff (diff B E) A).length+v ≤ t := by unfold i l a v z; omega
  have v2 : i+a+z ≤ t := by
    have qz := sizes (diff (cap A W) B) E
    unfold i l a z v
    omega
  obtain ⟨L,M,sL,sM,sp⟩ := (sizeOfList (cap B E)).two
    (show 0 ≤ l-i by omega) i0 (by unfold l; omega)
  obtain ⟨F,G,sF,sG,sq⟩ := (sizeOfList (diff (diff E B) (cap A W))).two
    (show 0 ≤ (t:Int)-(l-i+a+q) by omega)
    (show 0 ≤ (t:Int)-(i+a+z) by omega) (by unfold a z at *; omega)
  have x1 : Small (R1 B E A W L F) t :=
    (sL.add (((sizeOfList (cap B A)).add (sizeOfList (diff (cap A W) B))).add sF)).weaken
      (by unfold a q; omega)
  have x2 : Small (R2 B E A W M G) t :=
    (sM.add ((sizeOfList (cap B A)).add ((sizeOfList (diff (diff (cap A W) B) E)).add sG))).weaken
      (by unfold a z; omega)
  have x4 : Small (R4 B E A M) t :=
    (sM.add ((sizeOfList (diff (diff B E) A)).add (sizeOfList (cap E A)))).weaken
      (by unfold v at v4; omega)
  obtain ⟨P,hP,mP⟩ := Extraction.avoid neg x1
  obtain ⟨R,hR,mR⟩ := Extraction.avoid neg x2
  obtain ⟨S,hS,mS⟩ := Extraction.avoid neg x4
  have f (X : List α) (h : X ∈ H) : Member H (fun p => p ∈ X) := ⟨X,h,fun _ => Iff.rfl⟩
  obtain ⟨p,q',bh,eh,ah,wh,p1,p2,p4⟩ :=
    Extraction.seven loc (f B hb) (f E he) (f A ha) (f W hw) hP hR hS
  rcases masks good wy sp sq bh ah eh wh with ⟨h,r⟩ | ⟨h,r⟩ | ⟨h,r⟩
  · exact p1.elim (mP p h) (mP q' r)
  · exact p2.elim (mR p h) (mR q' r)
  · exact p4.elim (mS p h) (mS q' r)
#print axioms cover
end Hyper.Pivot

-- ===== proof/Cross.lean =====
/- Cross-pivot exclusion with selective exterior deletion.
   Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace Hyper.Pivot
open Select Pack7 Round11
variable {α : Type} [DecidableEq α] {H : List (List α)} {k t s : Nat}
variable {B C E A G W : List α}

def out (A B C E : List α) := diff (diff (diff A B) E) C

theorem mark (av : Avoid H t) (cn : C.Nodup) (an : A.Nodup)
    (cnt : (cap E B).length + (U C B E).length + s +
      (cap (cap C E) G).length + (cap (cap C E) A).length ≤ t)
    (room : t ≤ (cap E B).length + (U C B E).length + (cap C B).length) :
    ∃ W ∈ H, Miss (cap E B) W ∧ Miss (U C B E) W ∧ Miss (cap (cap C E) G) W ∧
      Miss (cap (cap C E) A) W ∧
      (cap (out A B C E) W).length ≤ (out A B C E).length - s ∧
      (cap (cap C B) W).length + (cap (cap C E) W).length + t ≤
      (cap E B).length + (U C B E).length + (cap C B).length + (cap C E).length + s := by
  let K := cap (cap C E) (G ++ A)
  have kn : K.Nodup := nd (nd cn)
  have ks : K ⊆ cap (cap C E) G ++ cap (cap C E) A := by
    intro i hi
    simp only [K,inc,List.mem_append] at *
    grind
  have kl := kn.length_le_of_subset ks
  rw [List.length_append] at kl
  let n := t - ((cap E B).length + (U C B E).length + s + K.length)
  have nn : n ≤ (cap C B).length := by unfold n; omega
  obtain ⟨W,hw,m⟩ := av (cap E B ++ U C B E ++ (out A B C E).take s ++ K ++ (cap C B).take n)
    (by simp only [List.length_append,List.length_take]; unfold n; omega)
  have mk : Miss K W := fun i hi => m i (by simp [hi])
  have ms : Miss ((out A B C E).take (min s (out A B C E).length)) W := by
    intro i hi
    have sub : i ∈ (out A B C E).take s := by
      rw [← List.take_take, List.take_length] at hi
      exact hi
    exact m i (by simp [sub])
  have on' : (out A B C E).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (List.filter_sublist.nodup an))
  have r := boundTrace on' (Nat.min_le_right _ _) ms
  refine ⟨W,hw,fun i hi => m i (by simp [hi]),fun i hi => m i (by simp [hi]),?_,?_,by omega,?_⟩
  · intro i hi
    apply mk i
    simp only [K,inc,List.mem_append] at *
    grind
  · intro i hi
    apply mk i
    simp only [K,inc,List.mem_append] at *
    grind
  · have mx : Miss ((cap C B).take n) W := fun i hi => m i (by simp [hi])
    have ax := boundTrace (nd cn) nn mx
    have sz : K ⊆ diff (cap C E) W := fun i hi => indf.mpr ⟨(inc.mp hi).1,mk i hi⟩
    have kz := kn.length_le_of_subset sz
    have zz := sizes (cap C E) W
    unfold n at ax
    omega

theorem overlap (an : A.Nodup) (wu : Miss (U C B E) W)
    (wa : Miss (cap (cap C E) A) W) :
    (diff (diff (cap A W) B) E).length ≤ (cap (out A B C E) W).length ∧
    (diff (cap A W) B).length ≤ (cap (V E B C) W).length + (cap (out A B C E) W).length := by
  have dn : (diff (cap A W) B).Nodup := List.filter_sublist.nodup (nd an)
  constructor
  · have nn : (diff (diff (cap A W) B) E).Nodup := List.filter_sublist.nodup dn
    apply nn.length_le_of_subset
    intro i hi
    have h := wu i
    simp only [U,out,inc,indf] at hi h ⊢
    grind
  · rw [← List.length_append]
    apply dn.length_le_of_subset
    intro i hi
    have h := wu i
    have a := wa i
    simp only [U,V,out,inc,indf,List.mem_append] at hi h a ⊢
    grind

theorem capV (un : Uniform H k) (loc : LocalSets H 7) (bad : ¬TauLE H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H) (hw : W ∈ H)
    (good : Miss (cap C E) B) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (cg : (cap E B).length ≤ (cap C G).length)
    (wy : Miss (cap E B) W) (wu : Miss (U C B E) W) (wg : Miss (cap (cap C E) G) W)
    (l : (cap C B).length + (V E B C).length + (cap (cap C E) G).length ≤ t)
    (r : (cap (cap C B) W).length + (cap (cap E B) G).length +
      (cap (cap C E) G).length + (cap (cap C E) W).length ≤ t) :
    (cap (V E B C) W).length + 4*t + 2*(cap E B).length ≤
      4*k + (cap C B).length + 2*(cap (cap C E) G).length := by
  have av := avoid_of_not (fun b : Bound H t => bad (liftBound b))
  have w := unionBound un loc he hb hw wy bad
  obtain ⟨bw,_,ew⟩ := traceH (F:=[]) un hb hc he hw good wy wu
  have bd : (cap B W).length = (cap (cap C B) W).length + (cap (D B C E) W).length := by
    have clearF : ∀ l : List α, l.filter (fun _ => false) = [] := by intro l; induction l <;> simp_all only [List.filter_cons_of_neg, List.filter_nil, Bool.false_eq_true, not_false_eq_true]
    simpa [cap,diff,clearF] using bw
  have tr := tracePair (un B hb).1 (un C hc).1 (un E he).1 (un G hg).1 gx
  have gl := (un G hg).2
  have vg := sizes (V E B C) G
  apply Classical.byContradiction
  intro h
  exact fiveG loc av hb hc he hg hw good gx gd wy wu wg (by omega) r (by omega)

/-- Deleting s exterior points can leave a residue of size at most d. -/
theorem switch {d : Nat}
    (un : Uniform H k) (loc : LocalSets H 7)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H) (ha : A ∈ H)
    (good : Miss (cap C E) B) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (ay : Miss (cap B E) A) (cg : (cap E B).length ≤ (cap C G).length)
    (leak : (out A B C E).length ≤ s+d)
    (cnt : (cap E B).length + (U C B E).length + s +
      (cap (cap C E) G).length + (cap (cap C E) A).length ≤ t)
    (room : t ≤ (cap E B).length + (U C B E).length + (cap C B).length)
    (left : (cap C B).length + (V E B C).length + (cap (cap C E) G).length ≤ t)
    (right : (cap E B).length + k + s + (cap (cap E B) G).length +
      (cap (cap C E) G).length ≤ 2*t)
    (base : k + (cap E A).length ≤ t + (cap B E).length + (cap B A).length)
    (pay : (cap B A).length + (V E B C).length + d ≤ t)
    (total : 5*k + (cap E A).length + d + (cap C B).length +
      2*(cap (cap C E) G).length ≤ 6*t + 2*(cap E B).length)
    (split : k + 2*(cap B A).length + 2*d ≤ 2*t) : TauLE H t := by
  apply Classical.byContradiction
  intro bad
  have av := avoid_of_not (fun b : Bound H t => bad (liftBound b))
  obtain ⟨cn,cl⟩ := un C hc
  have an := (un A ha).1
  obtain ⟨W,hw,wy,wu,wg,wa,wr,cut⟩ := mark av cn an cnt room
  have len := (basic (un B hb).1 cn (un E he).1 good).2.1
  have v := capV un loc bad hb hc he hg hw good gx gd cg wy wu wg left (by omega)
  obtain ⟨z,q⟩ := overlap an wu wa
  have vm := sizes (V E B C) W
  have yw : Miss (cap B E) W := fun i hi => wy i (inc.mpr (inc.mp hi).symm)
  exact bad <| cover un loc hb he ha hw ay yw base (by omega) (by omega) (by omega)

#print axioms switch
end Hyper.Pivot

-- ===== proof/Glue.lean =====
/- Two-direction contact constraints. Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 5000000
namespace Hyper.Switch13
open Pivot Pack7 Select
variable {α : Type} [DecidableEq α] {H : List (List α)} {k t x y z : Nat}
variable {B C E A G : List α}

theorem measure (bn : B.Nodup) (cn : C.Nodup) (en : E.Nodup) (an : A.Nodup)
    (ay : Miss (cap E B) A) :
    (out A B C E).length + (cap B A).length + (cap E A).length +
      (cap (U C B E) A).length = A.length := by
  have h1 := sizes A B
  have h2 := sizes (diff A B) E
  have h3 := sizes (diff (diff A B) E) C
  have p : (cap (diff A B) E).length = (cap E A).length := by
    apply cardtrans (nd (List.filter_sublist.nodup an)) (nd en)
    intro v
    have := ay v
    simp only [inc] at this ⊢
    grind
  have q : (cap (diff (diff A B) E) C).length = (cap (U C B E) A).length := by
    apply cardtrans (nd (List.filter_sublist.nodup (List.filter_sublist.nodup an)))
      (nd (List.filter_sublist.nodup (List.filter_sublist.nodup cn)))
    intro v
    simp only [inc]
    grind
  have p1 := inclen an bn
  unfold out
  omega

theorem revZ (cn : C.Nodup) (en : E.Nodup) (L : List α) :
    (cap (cap C E) L).length = (cap (cap E C) L).length := by
  apply cardtrans (nd (nd cn)) (nd (nd en))
  intro v
  simp only [inc]
  grind

def OK (k t x y z g G h m n a w : Int) : Prop :=
    let b0 := 4*k-4*t-2*x+y+2*g
    let r := max 0 (k-n-m-a-w)
    t ≤ x+(k-y-z)+y ∧ 0 ≤ w ∧ x+(k-y-z)+g+G+w ≤ t ∧
    x+k-t+h+g+w ≤ t ∧ y+(k-x-z)+g ≤ t ∧
    k+n ≤ t+x+m ∧ m+(k-x-z)+r ≤ t ∧ k+n+b0+r ≤ 2*t ∧
    k+2*m+2*r ≤ 2*t

theorem run {g j a w : Int} (un : Uniform H k) (loc : LocalSets H 7)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H) (ha : A ∈ H)
    (good : Miss (cap C E) B) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (ay : Miss (cap E B) A) (cg : x ≤ (cap C G).length)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (gz : ((cap (cap C E) G).length : Int) ≤ g)
    (az : ((cap (cap E C) A).length : Int) ≤ j)
    (low : a ≤ ((cap (U C B E) A).length : Int))
    (ok : OK k t x y z g j (cap B G).length (cap B A).length (cap E A).length a w) :
    TauLE H t := by
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨an,al⟩ := un A ha
  obtain ⟨_,lu,lv⟩ := basic bn cn en good
  have r1 := measure bn cn en an ay
  have r2 := revZ cn en A
  have r3 := inclen bn en
  have r4 := sizes (cap E B) G
  have r5 := trace bn en gx
  let d := max 0 ((k:Int)-(cap E A).length-(cap B A).length-a-w)
  unfold OK at ok
  dsimp only at ok
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := ok
  have d0 : 0 ≤ d := by unfold d; omega
  have d7 : (cap B A).length + ((k:Int)-x-z) + d ≤ t := o7
  have d8 : (k:Int)+(cap E A).length+(4*(k:Int)-4*t-2*x+y+2*g)+d ≤ 2*(t:Int) := o8
  have d9 : (k:Int)+2*(cap B A).length+2*d ≤ 2*(t:Int) := o9
  clear o7 o8 o9
  apply Pivot.switch (s:=w.toNat) (d:=d.toNat) un loc hb hc he hg ha good gx gd (swap ay)
  · omega
  · unfold d; omega
  all_goals omega

#print axioms run
end Hyper.Switch13

-- ===== proof/Front.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Integer routing for the unrestricted seven-edge problem.
-/
set_option maxHeartbeats 4000000
namespace Front
open Stability
variable {k t x y z g r f : Int}

structure Base (k t x y z : Int) : Prop where
  big : 3 ≤ k
  near : 16*k ≤ 19*t
  lim : t ≤ k
  xy : x ≥ y
  yz : y ≥ z
  nz : z ≥ 0
  lex : 2*x+y ≤ 2*k-t+1
  lo : 2*y ≥ 2*t-k
  up : z ≤ x+y-3*t+2*k-1
  bot : z ≥ x-k+t ∨ z ≥ 5*t-4*k+x-y+1
  deficit : 2 ≤ 11*k-13*t

theorem base (H : Inputs k t x y z) (near : 16*k ≤ 19*t) : Base k t x y z :=
  ⟨H.big,near,H.limit,H.xy,H.yz,H.nz,H.lex,lowerY H,(constraints H).1,
   (constraints H).2,(profile H).1⟩

-- g and f are allowances on Z, r is the number to exclude in Y at the second query.
structure Choice (k t x y z g r f : Int) : Prop where
  first : g = max 0 (k-t+z-x+1)
  reserve : r = max (k-x-y+1) (3*k-3*t-z+g-1)
  second : f = max 0 (y+z+r-t)

theorem existChoice (k t x y z : Int) : ∃ g r f, Choice k t x y z g r f :=
  ⟨_,_,_,rfl,rfl,rfl⟩

theorem guards (h : Base k t x y z) (c : Choice k t x y z g r f) :
    1 ≤ x ∧ 0 ≤ k-x-y ∧ 0 ≤ k-y-z ∧ 0 ≤ k-x-z ∧
    0 ≤ g ∧ 0 ≤ f ∧ g+f ≤ z ∧ 0 ≤ r ∧ r ≤ x ∧
    k-x+1+z-g ≤ t ∧ y+r+z-f ≤ t ∧ x-r+(k-x-y) < x ∧
    k-y-z+f ≤ 2*t-k ∧ k-z+f+x-1 ≤ 5*t-3*k ∧ g ≤ f ∧
    y+(k-x-z)+g ≤ t ∧ x+(k-y-z)+g+f ≤ t := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases c with ⟨_,_,_⟩
  omega

theorem short {p q : Int} (h : Base k t x y z) (c : Choice k t x y z g r f)
    (hx : x ≤ p) (hp : p ≤ k-y-z+f) (hq : q < x) (hq0 : 0 ≤ q)
    (fail : ¬ Fits449 k t p y q) :
    q ≤ p+y-3*t+2*k-1 := by
  have gd := guards h c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,j1,j2,_⟩ := gd
  have := h.lo
  have := h.xy
  have := h.big
  have := h.near
  apply Classical.byContradiction
  intro hn
  by_cases a : y ≥ q
  · apply fail
    apply fit449 <;> omega
  · apply fail
    apply mirror449
    apply fit449 <;> omega

theorem auxBound (h : Base k t x y z) (c : Choice k t x y z g r f) (g0 : g ≠ 0) :
    4*k-5*t+x-z+2*f-1 ≤ 0 ∧ y+f+(k-x-z) ≤ t ∧ 3*k-3*t+f-1 ≤ t := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases c with ⟨aa,bb,cc⟩
  have ga : g = k-t+z-x+1 := by omega
  have fa : f = g ∨ f = y+z+4*k-5*t-x := by omega
  have weak : y+z+4*k-5*t-x ≤ f := by omega
  clear aa bb cc
  rcases fa with h|h <;> omega

variable {q i j o h a b c d e : Int}

structure Hard (k t x y z g r f q i j o h : Int) : Prop where
  B : Base k t x y z
  C : Choice k t x y z g r f
  gn : g ≠ 0
  fi : j ≤ f
  j0 : 0 ≤ j
  oh : o ≤ k-x-z
  qo : q+o+x ≤ k
  qf : q ≤ 3*k-3*t-z+j-1
  hg : h ≤ 3*k-3*t-z+g-1
  five : 2*t < x+y+(k-x-z)+(k-y-z)+2*g+j+q-i
  four : 3*t < 2*k+i+2*j+o

theorem shape (H : Hard k t x y z g r f q i j o h) :
    g=k-t+z-x+1 ∧ f=y+z+4*k-5*t-x := by
  rcases H with ⟨⟨_,_,_,_,_,_,_,_,_,_,_⟩,⟨aa,bb,cc⟩,_,_,_,_,_,_,_,_,_⟩
  have ga : g = k-t+z-x+1 := by omega
  have fa : f = g ∨ f = y+z+4*k-5*t-x := by omega
  have weak : y+z+4*k-5*t-x ≤ f := by omega
  clear aa bb cc
  refine ⟨ga,?_⟩
  apply Classical.byContradiction
  intro n2
  have fg := fa.resolve_right n2
  have fl : y+z+4*k-5*t-x < f := by omega
  have hi : q-i ≤ 3*k-3*t-x+2*f-1 := by omega
  have h0 : 5*k-5*t-2*z+2*g+3*f-x-1 ≤ 0 := by omega
  omega


theorem front (H : Hard k t x y z g r f q i j o h) :
    19*k-22*t+3*z+3*y-6*x ≥ 0 := by
  obtain ⟨ga,fa⟩ := shape H
  rcases H with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  omega

#print axioms base
#print axioms guards
#print axioms short
#print axioms auxBound
#print axioms shape
#print axioms front
end Front

-- ===== proof/Forward.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Selection of the two actual response edges and final covers.
-/
set_option maxHeartbeats 4000000
namespace Hyper.Fwd
open Select Pack7
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat} {g r f : Int}

theorem forced (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (hf : F ∈ H)
    (yEq : (cap C B).length = y)
    (early : Early H x y) (base : Front.Base k t x y z)
    (cc : Front.Choice k t x y z g r f)
    (miss : Miss (cap C B) F)
    (hp : ((cap C F).length : Int) ≤ (k:Int)-y-z+f) (hq : (cap B F).length < x) :
    x ≤ (cap C F).length ∧
    ((cap B F).length : Int) ≤ ((cap C F).length : Int)+y-3*t+2*k-1 := by
  have bc := inclen (un B hb).1 (un C hc).1
  have hx := early B hb C hc F hf (swap miss) (.inl (by omega)) hq
  have ne := no449 un (liftLocal loc) av hb hf hc (swap (turn (swap miss)))
  rw [bc, yEq, inclen (un F hf).1 (un C hc).1] at ne
  exact ⟨hx,Front.short base cc (by omega) hp (by omega) (by omega) ne⟩

theorem twoRefined (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Early H x y) (base : Front.Base k t x y z)
    (cc : Front.Choice k t x y z g r f) :
    ∃ G ∈ H, ∃ F ∈ H, Miss (cap C B) G ∧ Miss (D B C E) G ∧
    ((cap (cap C E) G).length : Int) ≤ g ∧ Miss (cap C B) F ∧
    Miss (cap (cap E B) G) F ∧ Miss (cap (cap C E) G) F ∧
    ((cap (cap C E) F).length : Int) ≤ f ∧ (cap B F).length < x ∧
    ((cap (cap C E) F).length : Int) ≤
        max 0 ((y:Int)+z+max ((k:Int)-x-y+1) ((cap B G).length : Int)-t) ∧
    (cap B G).length < x := by
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨hx,hd,h0,h1,ng,nf,gf,nr,rx,cg,cf,weak,h2,h3,gf',h4,h5⟩ := Front.guards base cc
  clear h0 h1 h2 h3 h4 h5 el lv hd
  have cost : (cap C B).length + (D B C E).length + ((cap E B).length - (x-1)) +
      ((cap C E).length - g.toNat) ≤ t := by omega
  obtain ⟨G,hg,gx,gd,gy,gz⟩ := chooseG av (nd en) (nd cn) cost
  clear cost cg
  have ⟨ag,bg,ex⟩ := tracePair bn cn en (un G hg).1 gx
  clear ex
  have d0 := disjoint gd
  have ug := sizes (U C B E) G
  have capg : ((cap C G).length : Int) ≤ (k:Int)-y-z+g := by omega
  have ⟨_,ql⟩ := forced un loc av hb hc hg yEq early base cc gx (by omega) (by omega)
  clear ug bg cl lu gf'
  have rr := cc.reserve
  have r1 : 3*(k:Int)-3*t-z+g-1 ≤ r := by rw [rr]; exact Int.le_max_right _ _
  have qg : (cap B G).length < x := by omega
  let r' := max ((k:Int)-x-y+1) ((cap B G).length : Int)
  let f' := max 0 ((y:Int)+z+r'-t)
  have rd : (k:Int)-x-y+1 ≤ r' := Int.le_max_left _ _
  have rq : ((cap B G).length:Int) ≤ r' := Int.le_max_right _ _
  have rl : r' ≤ r := by unfold r'; omega
  have fl : f' ≤ f := by have := cc.second; unfold f'; omega
  have f1 : (y:Int)+z+r'-t ≤ f' := Int.le_max_right _ _
  have f0 : 0 ≤ f' := Int.le_max_left _ _
  clear rr capg ql r1 gy
  have yroom : (cap (cap E B) G).length + ((x:Int)-r').toNat ≤ (cap E B).length := by omega
  clear d0 ag
  have zroom : (cap (cap C E) G).length + f'.toNat ≤ (cap C E).length := by omega
  have cost' : (cap C B).length + ((cap E B).length - ((x:Int)-r').toNat) +
      ((cap C E).length - f'.toNat) ≤ t := by omega
  obtain ⟨F,hf,fx,fy,fz,af,bf⟩ := chooseF av (nd en) (nd cn) yroom zroom cost'
  clear cost' zroom yroom cf gf nr
  have df := sizes (D B C E) F
  have q := trace bn en fx
  have j : ((cap (cap C E) F).length : Int) ≤ f' := by omega
  exact ⟨G,hg,F,hf,gx,gd,by omega,fx,fy,fz,by omega,by omega,j,qg⟩

#print axioms twoRefined

theorem close (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Early H x y) (base : Front.Base k t x y z)
    (cc : Front.Choice k t x y z g r f) (bad : ¬TauLE H t) :
    ∃ G ∈ H, Miss (cap C B) G ∧ Miss (D B C E) G ∧
    ((cap (cap C E) G).length : Int) ≤ g ∧ x ≤ (cap C G).length ∧
    ((cap B G).length : Int) ≤ 4*(k:Int)-4*t-x ∧ 0 ≤ (k:Int)-t+z-x ∧
    19*(k:Int)-22*t+3*z+3*y-6*x ≥ 0 := by
  obtain ⟨G,hg,F,hf,gx,gd,gz,fx,fy,fz,jf,qx,extraRule,qh⟩ :=
    twoRefined un loc av hb hc he good xEq yEq zEq early base cc
  clear extraRule
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨fn,fl⟩ := un F hf
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨i1,i2,i3⟩ := tracePair bn cn en fn fx
  have df := sizes (D B C E) F
  have uf := sizes (U C B E) F
  have vf := sizes (V E B C) F
  have capf : ((cap C F).length : Int) ≤ (k:Int)-y-z+((cap (cap C E) F).length : Int) := by omega
  obtain ⟨xp,qs⟩ := forced un loc av hb hc hf yEq early base cc fx (by omega) qx
  have ov : ((cap (V E B C) F).length : Int) ≤ (k:Int)-x-z := by omega

  have ug := sizes (U C B E) G
  have gt := (tracePair bn cn en (un G hg).1 gx).2.1
  have capg : ((cap C G).length : Int) ≤ (k:Int)-y-z+g := by omega
  have gf := (Front.guards base cc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cg,hs⟩ := forced un loc av hb hc hg yEq early base cc gx (by omega) qh
  have shq : ((cap B F).length : Int) ≤ 3*(k:Int)-3*t-z+(cap (cap C E) F).length-1 := by omega
  have shb : ((cap B G).length : Int) ≤ 3*(k:Int)-3*t-z+g-1 := by omega
  have capfv : ((cap B F).length : Int)+(cap (V E B C) F).length+x ≤ k := by omega
  clear uf vf ug gt i2 i3 capf capg qh xp qs hs
  have lft := (Front.guards base cc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rht := (Front.guards base cc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ng := (Front.guards base cc).2.2.2.2.1
  obtain ⟨b0,c0,e0,f0,g0⟩ := selectedMembers hb hc he hf hg
  obtain ⟨v5,v4,miss⟩ := selectedValid good fx gx gd fy fz
  obtain ⟨X,Y,Z,U0,_,O,J,GZ,Q,N,D0⟩ := selectedSmall B C E F G
  have h5 : ¬(g=0 ∨ (x:Int)+y+(k-x-z:Int)+(k-y-z:Int)+2*g+(cap (cap C E) F).length+
        (cap B F).length-(cap (cap E B) F).length ≤ 2*(t:Int)) := by
    intro hh
    apply bad
    exact Extraction.five (s:=cells B C E F G) loc b0 c0 e0 f0 g0 v5 miss
      X Y O U0 J (GZ.weaken gz) D0 (by omega) (by omega) (by omega)
  have g0' : g ≠ 0 := fun hg0 => h5 (.inl hg0)
  have h5' := Int.lt_of_not_ge (fun hn => h5 (.inr hn))
  clear h5
  have ⟨e1,e3,e4⟩ := Front.auxBound base cc g0'
  have h4 : (3:Int)*t < 2*(k:Int)+(cap (cap E B) F).length+2*(cap (cap C E) F).length+
      (cap (V E B C) F).length := by
    apply Int.lt_of_not_ge
    intro hh
    have yl : (0:Int) ≤ y := by omega
    obtain ⟨a,ha,ay,l1,l2,l3,tot⟩ := Route.simple (q:=(cap B F).length)
      (i:=(cap (cap E B) F).length) (j:=(cap (cap C E) F).length)
      yl ng (by omega) jf rht e3 ov (by omega) (by omega) hh
    apply bad
    exact Extraction.four (s:=cells B C E F G) loc b0 c0 e0 f0 v4
      X Y Z U0 O J Q N ha (by omega) (by omega) (by omega) (by omega) (by omega)

  have hard : Front.Hard k t x y z g r f (cap B F).length (cap (cap E B) F).length
      (cap (cap C E) F).length (cap (V E B C) F).length (cap B G).length :=
    ⟨base, cc, g0', jf, by omega, ov, capfv, shq, shb, h5', h4⟩
  have gg := (Front.shape hard).1
  exact ⟨G,hg,gx,gd,gz,cg,by omega,by omega,Front.front hard⟩

#print axioms close
end Hyper.Fwd

-- ===== proof/Reverse.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Two reverse responses under the weaker contact rule.
-/
set_option maxHeartbeats 4000000
namespace Hyper.Back
open Stability
section
variable {k t x y z g r f : Int}
structure Base (k t x y z : Int) : Prop where
  big : 3 ≤ k
  near : 16*k ≤ 19*t
  lim : 70*t ≤ 59*k+1
  xy : x ≤ y
  mid : 2*x ≥ 2*t-k
  lex : 2*y+x ≤ 2*k-t+1
  top : z ≤ x+y+2*k-3*t-1
  gl : 0 ≤ k-t+z-y
  forward : 19*k-22*t+3*z+3*x-6*y ≥ -10

theorem guards (h : Base k t x y z) (c : R11.Choice k t x y z g r f) :
    1 ≤ x ∧ 0 ≤ k-x-y ∧ 0 ≤ k-y-z ∧ 0 ≤ k-x-z ∧
    0 ≤ g ∧ 0 ≤ f ∧ g+f ≤ z ∧ 0 ≤ r ∧ r ≤ x ∧
    k-x+1+z-g ≤ t ∧ y+r+z-f ≤ t ∧ x-r+(k-x-y) < x ∧
    k-y-z+f ≤ 2*t-k ∧ k-z+f+x-1 ≤ 5*t-3*k ∧ g ≤ f ∧
    y+(k-x-z)+g ≤ t ∧ x+(k-y-z)+g+f ≤ t := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_⟩
  rcases c with ⟨_,_,_⟩
  omega

theorem short {p q : Int} (h : Base k t x y z) (c : R11.Choice k t x y z g r f)
    (hx : x ≤ p) (hp : p ≤ k-y-z+f) (hq : q < x) (hq0 : 0 ≤ q)
    (fail : ¬ Fits449 k t p y q) (fail2 : ¬ Fits449 k t y p q) :
    q ≤ p+y-3*t+2*k-1 := by
  have gd := guards h c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,j1,j2,_⟩ := gd
  have hmid := h.mid
  have hxy := h.xy
  have hbig := h.big
  have hnt := h.near
  have hlex := h.lex
  apply Classical.byContradiction
  intro hn
  by_cases a : p ≥ y
  · apply fail
    apply fit449 <;> omega
  · apply fail2
    apply fit449 <;> omega
end

open Select Pack7
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat} {g r f : Int}

def Weak (H : List (List α)) (x y : Nat) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, Miss (cap A B) C →
    (cap A B).length = y → (cap A C).length < x → x ≤ (cap B C).length

theorem forced (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (hf : F ∈ H)
    (yEq : (cap C B).length = y)
    (early : Weak H x y) (base : Base k t x y z)
    (cc : R11.Choice k t x y z g r f)
    (miss : Miss (cap C B) F)
    (hp : ((cap C F).length : Int) ≤ (k:Int)-y-z+f) (hq : (cap B F).length < x) :
    x ≤ (cap C F).length ∧
    ((cap B F).length : Int) ≤ ((cap C F).length : Int)+y-3*t+2*k-1 := by
  have bc := inclen (un B hb).1 (un C hc).1
  have hx := early B hb C hc F hf (swap miss) (by omega) hq
  have ne := no449 un (liftLocal loc) av hb hf hc (swap (turn (swap miss)))
  rw [bc, yEq, inclen (un F hf).1 (un C hc).1] at ne
  have ne2 := no449 un (liftLocal loc) av hf hb hc (turn (swap miss))
  rw [bc, yEq, inclen (un F hf).1 (un C hc).1, inclen (un F hf).1 (un B hb).1] at ne2
  exact ⟨hx,short base cc (by omega) hp (by omega) (by omega) ne ne2⟩

theorem twoRefined (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Weak H x y) (base : Base k t x y z)
    (cc : R11.Choice k t x y z g r f) :
    ∃ G ∈ H, ∃ F ∈ H, Miss (cap C B) G ∧ Miss (D B C E) G ∧
    ((cap (cap C E) G).length : Int) ≤ g ∧ Miss (cap C B) F ∧
    Miss (cap (cap E B) G) F ∧ Miss (cap (cap C E) G) F ∧
    ((cap (cap C E) F).length : Int) ≤ f ∧ (cap B F).length < x ∧
    ((cap (cap C E) F).length : Int) ≤
        max 0 ((y:Int)+z+max ((k:Int)-x-y+1) ((cap B G).length : Int)-t) ∧
    (cap B G).length < x := by
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨hx,hd,h0,h1,ng,nf,gf,nr,rx,cg,cf,weak,h2,h3,gf',h4,h5⟩ := guards base cc
  clear h0 h1 h2 h3 h4 h5 el lv hd
  have cost : (cap C B).length + (D B C E).length + ((cap E B).length - (x-1)) +
      ((cap C E).length - g.toNat) ≤ t := by omega
  obtain ⟨G,hg,gx,gd,gy,gz⟩ := chooseG av (nd en) (nd cn) cost
  clear cost cg
  have ⟨ag,bg,ex⟩ := tracePair bn cn en (un G hg).1 gx
  clear ex
  have d0 := disjoint gd
  have ug := sizes (U C B E) G
  have capg : ((cap C G).length : Int) ≤ (k:Int)-y-z+g := by omega
  have ⟨_,ql⟩ := forced un loc av hb hc hg yEq early base cc gx (by omega) (by omega)
  clear ug bg cl lu gf'
  have rr := cc.reserve
  have r1 : 3*(k:Int)-3*t-z+g-1 ≤ r := by rw [rr]; exact Int.le_max_right _ _
  have qg : (cap B G).length < x := by omega
  let r' := max ((k:Int)-x-y+1) ((cap B G).length : Int)
  let f' := max 0 ((y:Int)+z+r'-t)
  have rd : (k:Int)-x-y+1 ≤ r' := Int.le_max_left _ _
  have rq : ((cap B G).length:Int) ≤ r' := Int.le_max_right _ _
  have rl : r' ≤ r := by unfold r'; omega
  have fl : f' ≤ f := by have := cc.second; unfold f'; omega
  have f1 : (y:Int)+z+r'-t ≤ f' := Int.le_max_right _ _
  have f0 : 0 ≤ f' := Int.le_max_left _ _
  clear rr capg ql r1 gy
  have yroom : (cap (cap E B) G).length + ((x:Int)-r').toNat ≤ (cap E B).length := by omega
  clear d0 ag
  have zroom : (cap (cap C E) G).length + f'.toNat ≤ (cap C E).length := by omega
  have cost' : (cap C B).length + ((cap E B).length - ((x:Int)-r').toNat) +
      ((cap C E).length - f'.toNat) ≤ t := by omega
  obtain ⟨F,hf,fx,fy,fz,af,bf⟩ := chooseF av (nd en) (nd cn) yroom zroom cost'
  clear cost' zroom yroom cf gf nr
  have df := sizes (D B C E) F
  have q := trace bn en fx
  have j : ((cap (cap C E) F).length : Int) ≤ f' := by omega
  exact ⟨G,hg,F,hf,gx,gd,by omega,fx,fy,fz,by omega,by omega,j,qg⟩

#print axioms twoRefined
end Hyper.Back

-- ===== proof/Start.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Keep the lexicographic restriction in the opposite orientation. -/
set_option maxHeartbeats 5000000
namespace Hyper.Back
open Hyper.Pack7
variable {α : Type} [DecidableEq α]

private theorem earliest2 {H : List (List α)} {k t : Nat}
    (uni : Uniform H k) (av : Avoid H t) (near : k ≤ 2*t) (lim : t ≤ k) :
    ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Miss (cap U V) W ∧
      (cap U W).length ≤ (cap V W).length ∧ (cap U V).length ≤ (cap U W).length ∧
      Early H (cap V W).length (cap U W).length ∧
      Weak H (cap U W).length (cap V W).length := by
  obtain ⟨I,hi,J,hj,L,hl,g,le,lt,early⟩ := earliest uni av near lim
  let P := fun b => ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Miss (cap U V) W ∧
     (cap V W).length = (cap J L).length ∧ (cap U W).length = b ∧
     (cap U V).length ≤ b
  obtain ⟨b,⟨U,hu,V,hv,W,hw,ok,hx,hy,hz⟩,mn⟩ :=
    minNat (P:=P) (cap I L).length ⟨I,hi,J,hj,L,hl,g,rfl,rfl,lt⟩
  have bound := mn (cap I L).length ⟨I,hi,J,hj,L,hl,g,rfl,rfl,lt⟩
  refine ⟨U,hu,V,hv,W,hw,ok,by omega,by omega,?_,?_⟩
  · intro A ha B hb C hc good test small
    have := early A ha B hb C hc good (by omega) (by omega)
    omega
  · intro A ha B hb C hc good test small
    have ab := inclen (uni A ha).1 (uni B hb).1
    have ac := inclen (uni A ha).1 (uni C hc).1
    have bc := inclen (uni B hb).1 (uni C hc).1
    by_cases h : (cap C A).length ≤ (cap C B).length
    · have := mn (cap C B).length ⟨C,hc,A,ha,B,hb,turn good,by omega,rfl,h⟩
      omega
    · have := mn (cap C A).length ⟨C,hc,B,hb,A,ha,turn (swap good),by omega,rfl,by omega⟩
      omega

theorem reduction2 {H : List (List α)} {k t : Nat}
    (uni : Uniform H k) (loc : LocalSets H 7) (bad : ¬ TauLE H t) (hk : k ≥ 3)
    (near : 6*t ≥ 5*k+2 ∨ (k=7 ∧ t=6) ∨ (k=13 ∧ t=11)) (lim : t ≤ k) :
    ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Miss (cap U V) W ∧
      Early H (cap V W).length (cap U W).length ∧
      Stability.Inputs k t (cap V W).length (cap U W).length (cap U V).length ∧
      Weak H (cap U W).length (cap V W).length := by
  have av := avoid_of_not (fun z : Bound H t => bad (liftBound z))
  obtain ⟨U,hu,V,hv,W,hw,good,xy,yz,best,wk⟩ := earliest2 uni av (by omega) lim
  have mid := middle uni loc hu hv hw good xy yz
  have m :
      2*((cap U W).length : Int) ≥ 2*(t:Int)-k ∨
      3*((cap V W).length : Int) ≥ 4*(t:Int)-2*k+1 := by
    apply Classical.byContradiction
    intro h
    apply bad
    obtain ⟨S,d,l,hit⟩ := mid
    exact ⟨S,d,by omega,hit⟩
  have pos : 0 < (cap V W).length := by omega
  have g := (tripleSizes (uni U hu).1 (uni V hv).1 (uni W hw).1 good).2.2
  rw [(uni W hw).2] at g
  have lex := pairBarrier uni av best pos hu hw (by omega) (.inl (by omega))
  have le : (cap V W).length ≤ t := by omega
  have local7 := liftLocal loc
  refine ⟨U,hu,V,hv,W,hw,good,best,?_,wk⟩
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,m,
    no449 uni local7 av hu hv hw good,
    ordinary uni local7 av hu hv hw good best le lim,
    targeted uni local7 av hu hv hw good best le⟩

#print axioms reduction2
end Hyper.Back

-- ===== proof/Lower16.lean =====
/-
Erdős 644 I. [verified] Charging only the exterior vertices in both responses.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 3000000
namespace Extraction
open Hyper Five
variable {α : Type} [DecidableEq α] {H : List (List α)} {t : Nat} {s : Cells α}

theorem fiveBoth13 {x y v u f g d : Int}
    (loc : LocalSets H 7) (B0 : Member H (B s)) (C0 : Member H (C s)) (E0 : Member H (E s))
    (F0 : Member H s.F) (G0 : Member H s.G) (valid : ∀ p, Valid s p)
    (miss : ∀ p, s.D p → ¬s.G p)
    (X : Small s.X x) (Y : Small s.Y y) (V : Small (fun p => s.V p ∧ both s p) v) (U : Small s.U u)
    (F : Small (fun p => s.Z p ∧ s.F p) f) (G : Small (fun p => s.Z p ∧ s.G p) g)
    (D : Small (fun p => s.D p ∧ s.F p) d)
    (l : x+v+g ≤ t) (r : y+u+f+g ≤ t)
    (tot : g=0 ∨ x+y+v+u+f+2*g+d ≤ 2*t) :
    TauLE H t := by
  apply Classical.byContradiction
  intro neg
  have piece : ∃ D1 D2 : α → Prop,
      Small D1 ((t:Int)-(x+v+g)) ∧ Small D2 ((t:Int)-(y+u+f+g)) ∧
      ((∀ p, s.Z p → ¬s.G p) ∨ (∀ p, s.D p → s.F p → D1 p ∨ D2 p)) := by
    rcases tot with h|h
    · subst g
      exact ⟨fun _ => False, fun _ => False, ⟨[],by simp; omega, fun _ => False.elim⟩,
        ⟨[],by simp; omega, fun _ => False.elim⟩,
        .inl (fun p z g => G.empty p ⟨z,g⟩)⟩
    · obtain ⟨D1,D2,d1,d2,sp⟩ := D.two (show 0 ≤ (t:Int)-(x+v+g) by omega)
        (show 0 ≤ (t:Int)-(y+u+f+g) by omega) (by omega)
      exact ⟨D1,D2,d1,d2,.inr (fun p d f => sp p ⟨d,f⟩)⟩
  obtain ⟨D1,D2,d1,d2,split⟩ := piece
  have vg : Small (fun p => s.V p ∧ both s p) v := V
  have ua : Small (fun p => s.U p ∧ active s p) u := U.restrict (fun _ h => h.1)
  have za : Small (fun p => s.Z p ∧ active s p) (f+g) :=
    (F.add G).restrict (fun p h => h.2.imp (fun fp => ⟨h.1,fp⟩) (fun gp => ⟨h.1,gp⟩))
  have h1 : Small (Thin s D1) t := (X.add (vg.add (G.add d1))).weaken (by omega)
  have h2 : Small (Right s D2) t := (Y.add (ua.add (za.add d2))).weaken (by omega)
  obtain ⟨L,L0,mL⟩ := avoid neg h1
  obtain ⟨M,M0,mM⟩ := avoid neg h2
  obtain ⟨p,q,w1,w2,w3,w4,w5,w6,w7⟩ := seven loc B0 C0 E0 F0 G0 L0 M0
  rcases cut miss split (valid p) (valid q) ⟨w1,w2,w3,w4,w5⟩ with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact w6.elim (mL p hp) (mL q hq)
  · exact w7.elim (mM p hp) (mM q hq)

#print axioms fiveBoth13
end Extraction

namespace Hyper.Select
open Extraction
variable {α : Type} [DecidableEq α]

theorem actualV13 (B C E F G : List α) :
    Small (fun p => (cells B C E F G).V p ∧ Five.both (cells B C E F G) p)
      (cap (cap (V E B C) F) G).length := by
  refine ⟨_, Int.le_refl _, fun p h => ?_⟩
  exact inc.mpr ⟨inc.mpr ⟨h.1,h.2.1⟩,h.2.2⟩

end Hyper.Select

namespace Hyper.Back
open Select
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat} {g : Int}

/-- The unconditional five-anchor and conditional four-anchor failures without an ordering hypothesis on x and y.
The exterior charge in the five-anchor estimate is exactly the common trace. -/
theorem lower (un : Uniform H k) (loc : LocalSets H 7) (bad : ¬TauLE H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H) (hf : F ∈ H)
    (good : Miss (cap C E) B)
    (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (gz : ((cap (cap C E) G).length:Int) ≤ g)
    (fx : Miss (cap C B) F) (fy : Miss (cap (cap E B) G) F)
    (fz : Miss (cap (cap C E) G) F)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (lft : (y:Int)+((k:Int)-x-z)+g ≤ t)
    (rht : (x:Int)+((k:Int)-y-z)+g+(cap (cap C E) F).length ≤ t)
    (l1 : (y:Int)+(cap (cap C E) F).length+((k:Int)-x-z) ≤ t)
    (l2 : ((cap B F).length:Int)+z ≤ t) :
    g ≠ 0 ∧
    2*(t:Int) < (x:Int)+y+(cap (cap (V E B C) F) G).length+((k:Int)-y-z)+2*g+
      (cap (cap C E) F).length+(cap B F).length-(cap (cap E B) F).length ∧
    ((k:Int)+x+(cap B F).length+(cap (cap C E) F).length ≤ 2*(t:Int) →
    3*(t:Int) < 2*(k:Int)+(cap (cap E B) F).length+2*(cap (cap C E) F).length+
      (cap (V E B C) F).length) := by
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  have i1 := trace bn en fx
  have df := sizes (D B C E) F
  have vf := sizes (V E B C) F
  have vfg := sizes (cap (V E B C) F) G
  have ov : ((cap (V E B C) F).length : Int) ≤ (k:Int)-x-z := by omega
  obtain ⟨b0,c0,e0,f0,g0⟩ := selectedMembers hb hc he hf hg
  obtain ⟨v5,v4,miss⟩ := selectedValid good fx gx gd fy fz
  obtain ⟨X,Y,Z,U0,_,O,J,GZ,Q,N,D0⟩ := selectedSmall B C E F G
  have S := actualV13 B C E F G
  have h5 : ¬(g=0 ∨ (x:Int)+y+(cap (cap (V E B C) F) G).length+((k:Int)-y-z)+2*g+
        (cap (cap C E) F).length+(cap B F).length-(cap (cap E B) F).length ≤ 2*(t:Int)) := by
    intro hh
    apply bad
    exact Extraction.fiveBoth13 (s:=cells B C E F G) loc b0 c0 e0 f0 g0 v5 miss
      X Y S U0 J (GZ.weaken gz) D0 (by omega) (by omega) (by omega)
  refine ⟨fun h => h5 (.inl h),Int.lt_of_not_ge (fun hn => h5 (.inr hn)),?_⟩
  intro l3
  apply Int.lt_of_not_ge
  intro hh
  obtain ⟨a,ha,ay,w1,w2,w3,tot⟩ := Route.simple (q:=(cap B F).length)
    (i:=(cap (cap E B) F).length) (j:=(cap (cap C E) F).length)
    (f:=(cap (cap C E) F).length) (y:=y) (g:=g)
    (by omega) (by omega) (by omega) (by omega) rht l1 ov l2 l3 hh
  apply bad
  exact Extraction.four (s:=cells B C E F G) loc b0 c0 e0 f0 v4
    X Y Z U0 O J Q N ha (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms lower
end Hyper.Back

-- ===== proof/Prepare16.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Capacities after the reversed pair of responses.
-/
set_option maxHeartbeats 5000000
namespace Hyper.Back
open Select Pack7
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E : List α} {H : List (List α)}
variable {x y z : Nat} {g r f : Int}

theorem route16 {k t x y z g r f q h j : Int}
    (base : Base k t x y z)
    (cc : R11.Choice k t x y z g r f)
    (fw : 19*k-22*t+3*z+3*x-6*y ≥ 0)
    (jf : j ≤ f)
    (shq : q ≤ 3*k-3*t-z+j-1)
    (shb : h ≤ 3*k-3*t-z+g-1) :
    h ≤ 4*(k-t)-x ∧ q+z ≤ t ∧ y+j+(k-x-z) ≤ t := by
  rcases base with ⟨_,_,_,_,_,_,_,_,_⟩
  rcases cc with ⟨_,_,_⟩
  omega

theorem prepare16 (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Weak H x y) (base : Base k t x y z)
    (cc : R11.Choice k t x y z g r f)
    (fw : 19*(k:Int)-22*t+3*z+3*x-6*y ≥ 0) :
    ∃ G ∈ H, ∃ F ∈ H, Miss (cap C B) G ∧ Miss (D B C E) G ∧
    ((cap (cap C E) G).length : Int) ≤ g ∧ Miss (cap C B) F ∧
    Miss (cap (cap E B) G) F ∧ Miss (cap (cap C E) G) F ∧
    ((cap (cap C E) F).length : Int) ≤ f ∧ (cap B F).length < x ∧
    ((cap (cap C E) F).length : Int) ≤
        max 0 ((y:Int)+z+max ((k:Int)-x-y+1) ((cap B G).length : Int)-t) ∧
    (cap B G).length < x ∧ x ≤ (cap C F).length ∧ x ≤ (cap C G).length ∧
    ((cap B F).length : Int) ≤ 3*(k:Int)-3*t-z+(cap (cap C E) F).length-1 ∧
    ((cap B G).length : Int) ≤ 4*((k:Int)-t)-x ∧
    ((cap B F).length : Int)+(cap (V E B C) F).length+x ≤ k ∧
    ((cap B F).length : Int)+z ≤ t ∧
    (y:Int)+(cap (cap C E) F).length+((k:Int)-x-z) ≤ t := by
  obtain ⟨G,hg,F,hf,gx,gd,gz,fx,fy,fz,jf,qx,extraRule,qh⟩ :=
    twoRefined un loc av hb hc he good xEq yEq zEq early base cc
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨fn,fl⟩ := un F hf
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨i1,i2,i3⟩ := tracePair bn cn en fn fx
  have df := sizes (D B C E) F
  have uf := sizes (U C B E) F
  have vf := sizes (V E B C) F
  have capf : ((cap C F).length : Int) ≤ (k:Int)-y-z+((cap (cap C E) F).length : Int) := by omega
  obtain ⟨xp,qs⟩ := forced un loc av hb hc hf yEq early base cc fx (by omega) qx
  have ov : ((cap (V E B C) F).length : Int) ≤ (k:Int)-x-z := by omega

  have ug := sizes (U C B E) G
  have gt := (tracePair bn cn en (un G hg).1 gx).2.1
  have capg : ((cap C G).length : Int) ≤ (k:Int)-y-z+g := by omega
  have gf := (guards base cc).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨xg,hs⟩ := forced un loc av hb hc hg yEq early base cc gx (by omega) qh
  have shq : ((cap B F).length : Int) ≤ 3*(k:Int)-3*t-z+(cap (cap C E) F).length-1 := by omega
  have shb : ((cap B G).length : Int) ≤ 3*(k:Int)-3*t-z+g-1 := by omega
  have capfv : ((cap B F).length : Int)+(cap (V E B C) F).length+x ≤ k := by omega
  obtain ⟨hmax,pay2,pay3⟩ := route16 base cc fw jf shq shb
  exact ⟨G,hg,F,hf,gx,gd,gz,fx,fy,fz,jf,qx,extraRule,qh,xp,xg,shq,hmax,capfv,pay2,pay3⟩

#print axioms prepare16
end Hyper.Back

-- ===== proof/Cover551.lean =====
/- Erdős #644. [verified] Three-query cover on the reversed orientation.
   Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 4000000
namespace Hyper.Cover551
open Select Extraction Hyper.CoverH
variable {α : Type} [DecidableEq α] {H : List (List α)}
variable {B C E J : List α} {k t : Nat}

def one (B C E J : List α) (p : α) :=
  p ∈ cap E B ∨ p ∈ cap (cap C B) J ∨ p ∈ cap (cap C E) J ∨ p ∈ cap (U C B E) J

def two (B C E J : List α) (p : α) :=
  p ∈ cap B J ∨ p ∈ cap C E

def four (B C E : List α) (p : α) :=
  p ∈ cap C B ∨ p ∈ V E B C

theorem masks {p q : α} {A1 A2 : α → Prop}
    (good : Miss (cap C E) B) (miss : Miss (cap E B) J)
    (sp : ∀ u ∈ diff (diff B E) J, A1 u ∨ A2 u)
    (bh : p ∈ B ∨ q ∈ B) (ch : p ∈ C ∨ q ∈ C)
    (eh : p ∈ E ∨ q ∈ E) (jh : p ∈ J ∨ q ∈ J) :
    ((one B C E J p ∨ A1 p) ∧ (one B C E J q ∨ A1 q)) ∨
    ((two B C E J p ∨ A2 p) ∧ (two B C E J q ∨ A2 q)) ∨
    ((four B C E p) ∧ (four B C E q)) := by
  have gp := good p
  have gq := good q
  have mp := miss p
  have mq := miss q
  have a := sp p
  have b := sp q
  clear good miss sp
  simp only [one,two,four,U,V,inc,indf] at *
  grind

theorem close {x y z i j o q : Int}
    (un : Uniform H k) (loc : LocalSets H 7)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hj : J ∈ H)
    (good : Miss (cap C E) B) (miss : Miss (cap E B) J)
    (xe : ((cap E B).length : Int) = x)
    (ye : ((cap C B).length : Int) = y)
    (ze : ((cap C E).length : Int) = z)
    (ie : ((cap (cap C B) J).length : Int) = i)
    (je : ((cap (cap C E) J).length : Int) = j)
    (oe : ((cap (U C B E) J).length : Int) = o)
    (qe : ((cap B J).length : Int) = q)
    (l1 : x+i+j+o ≤ t)
    (l2 : q+z ≤ t) (l4 : y+((k:Int)-x-z) ≤ t)
    (pair : (k:Int)+z+i+j+o ≤ 2*t) : TauLE H t := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨_,_,vm⟩ := basic bn cn en good
  have ab := sizes B E
  rw [inclen bn en] at ab
  have aa := sizes (diff B E) J
  rw [eraseFirst (swap miss)] at aa
  let a := (k:Int)-x-q
  have loada := sizeOfList (diff (diff B E) J)
  have load1 : Small (one B C E J) (x+i+j+o) :=
    ((sizeOfList (cap E B)).add ((sizeOfList (cap (cap C B) J)).add
        ((sizeOfList (cap (cap C E) J)).add (sizeOfList (cap (U C B E) J))))).weaken (by omega)
  have load2 : Small (two B C E J) (q+z) :=
    ((sizeOfList (cap B J)).add (sizeOfList (cap C E))).weaken (by omega)
  have load4 : Small (four B C E) t :=
    ((sizeOfList (cap C B)).add (sizeOfList (V E B C))).weaken (by omega)
  let m := min a ((t:Int)-(x+i+j+o))
  have mn : 0 ≤ m := by unfold m a; omega
  have mx : m ≤ a := Int.min_le_left _ _
  obtain ⟨A1,A2,a1,a2,sp⟩ := loada.two mn (show 0 ≤ a-m by omega) (by unfold a; omega)
  have z1 := (load1.add a1).weaken (show _ ≤ (t:Int) by unfold m; omega)
  have z2 := (load2.add a2).weaken (show _ ≤ (t:Int) by unfold m a; omega)
  obtain ⟨P,hP,p1⟩ := Extraction.avoid neg z1
  obtain ⟨R,hR,p2⟩ := Extraction.avoid neg z2
  obtain ⟨S,hS,p4⟩ := Extraction.avoid neg load4
  have base (L : List α) (h : L ∈ H) : Member H (fun p => p ∈ L) := ⟨L,h,fun _ => Iff.rfl⟩
  obtain ⟨p,q,bh,ch,eh,jh,pv,rv,sv⟩ :=
    Extraction.seven loc (base B hb) (base C hc) (base E he) (base J hj) hP hR hS
  rcases masks good miss sp bh ch eh jh with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
  · exact pv.elim (p1 p l) (p1 q r)
  · exact rv.elim (p2 p l) (p2 q r)
  · exact sv.elim (p4 p l) (p4 q r)
#print axioms close
end Hyper.Cover551

-- ===== proof/Finish16.lean =====
/- Erdős #644. [verified] Integer arithmetic for an adaptive exterior exclusion.
   Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 4000000
namespace Finish
variable {k t x y z g G h H i p q o s j f m n a w : Int}

structure Base (k t x y z g G : Int) : Prop where
  big : 0 < k
  rate : 16*k ≤ 19*t
  cap : 70*t ≤ 59*k+69
  order : x ≥ y
  lex : 2*x+y ≤ 2*k-t+1
  mid : 2*y ≥ 2*t-k
  top : z ≤ x+y+2*k-3*t-1
  first : g = k-t+z-x+1
  rev : G = k-t+z-y+1
  bot : 1 ≤ g
  forward : 19*k-22*t+3*z+3*y-6*x ≥ 0

theorem direct (b : Base k t x y z g G) (hg : h ≤ 4*(k-t)-x)
    (Hmax : H ≤ 4*(k-t)-y)
    (fj : f = max 0 (x+z+max (k-x-y+1) H-t)) (zj : j ≤ f)
    (five : 2*t < x+y+s+(k-x-z)+2*G+j+q-i)
    (extra : 2*t < k+z+i+j+o)
    (four : 3*t < 2*k+i+2*j+o)
    (Umax : s ≤ k-y-z) (maxJ : q+o+y ≤ k)
    (L : (k-x-y+1 ≤ H ∧ m=H) ∨
      (H ≤ k-x-y+1 ∧ m=q ∧ q ≤ 3*k-3*t-z+j-1 ∧ o ≤ k-y-z))
    (nlo : y ≤ n) (nhi : n ≤ k-x-z+G) (alo : s ≤ a)
    (pick : w = min (6*t-5*k-g) (t-x-(k-y-z)-g-G)) :
    let b0 := 4*k-4*t-2*x+y+2*g
    let r := max 0 (k-n-m-a-w)
    t ≤ x+(k-y-z)+y ∧ 0 ≤ w ∧ x+(k-y-z)+g+G+w ≤ t ∧
    x+k-t+h+g+w ≤ t ∧ y+(k-x-z)+g ≤ t ∧
    k+n ≤ t+x+m ∧ m+(k-x-z)+r ≤ t ∧ k+n+b0+r ≤ 2*t ∧
    k+2*m+2*r ≤ 2*t := by
  have sum : s+(q+o) ≥ 5*t-y-3*k+z-2*G-3*f := by omega
  have small : s ≥ 5*t-4*k+z-2*G-3*f+2 := by omega
  have pair : q+o ≥ 5*t-4*k+2*z-2*G-3*f+2 := by omega
  have small2 : s ≥ 4*t-3*k-2*G-2*f+2 := by omega
  clear five four extra Umax maxJ sum
  rcases b with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  dsimp only
  rcases L with ⟨l,ml⟩ | ⟨l,ml,cl,ol⟩
  · have hh : f = x+z+H-t := by omega
    clear fj pair zj
    omega
  · have hh : f = G := by omega
    clear fj
    omega
theorem residual (b : Base k t x y z g G) (hg : h ≤ 4*(k-t)-x)
    (Hmax : H ≤ 4*(k-t)-y)
    (fj : f = max 0 (x+z+max (k-x-y+1) H-t)) (zj : j ≤ f)
    (five : 2*t < x+y+s+(k-x-z)+2*G+j+q-i)
    (extra : 2*t < k+z+i+j+o)
    (res : 2*t < k+y+q+j)
    (Umax : s ≤ o) (maxJ : q+o+n ≤ k)
    (L : m=q ∧ q ≤ 3*k-3*t-z+j-1 ∧ o ≤ k-y-z)
    (nlo : y ≤ n) (nhi : n ≤ k-x-z+j) (alo : o ≤ a)
    (pick : w = min (6*t-5*k-g) (t-x-(k-y-z)-g-j)) :
    let b0 := 4*k-4*t-2*x+y+2*g
    let r := max 0 (k-n-m-a-w)
    t ≤ x+(k-y-z)+y ∧ 0 ≤ w ∧ x+(k-y-z)+g+j+w ≤ t ∧
    x+k-t+h+g+w ≤ t ∧ y+(k-x-z)+g ≤ t ∧
    k+n ≤ t+x+m ∧ m+(k-x-z)+r ≤ t ∧ k+n+b0+r ≤ 2*t ∧
    k+2*m+2*r ≤ 2*t := by
  have strong : q+2*o ≥ 4*t-2*k-y-2*G-2*j+2 := by omega
  clear five extra Umax
  rcases b with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  have jl : j ≤ x+z+4*k-5*t-y := by omega
  clear fj zj Hmax
  dsimp only
  rcases L with ⟨l,c,p⟩
  omega
end Finish
#print axioms Finish.residual
#print axioms Finish.direct

-- ===== proof/Stable.lean =====
/- Cross-pivot assembly for Erdős 644, Part I. Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace Hyper.Switch13
open Select Pack7
variable {α : Type} [DecidableEq α] {H : List (List α)} {k t x y z : Nat}
variable {B C E G : List α}

theorem reverseStep {g l r f : Int}
    (un : Uniform H k) (loc : LocalSets H 7) (bad : ¬TauLE H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H)
    (good : Miss (cap C E) B) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (gz : ((cap (cap C E) G).length : Int) ≤ g) (cg : x ≤ (cap C G).length)
    (hmax : ((cap B G).length:Int) ≤ 4*((k:Int)-t)-x)
    (wk : Back.Weak H y x) (back : Back.Base k t y x z)
    (cc : R11.Choice k t y x z l r f) (bb : Finish.Base k t x y z g l) : False := by
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  have cn := (un C hc).1
  have en := (un E he).1
  have ez := inclen cn en
  have ze : (cap E C).length = z := ez.symm.trans zEq
  obtain ⟨I,hi,J,hj,iy,id',iz,jy,ij,ij',jf,_,rule,_,pj,pi,qb,hh,qmax,pay2,pay3⟩ :=
    Back.prepare16 un loc av hb he hc (swap good) yEq xEq ze wk back cc bb.forward
  have gg := Back.guards back cc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,gl,lft,rht⟩ := gg
  obtain ⟨_,five,four⟩ := Back.lower un loc bad hb he hc hi hj (swap good) iy id' iz jy ij ij'
    yEq xEq ze lft (by clear xEq yEq zEq gz cg hmax ez ze iz rule pj pi qb hh qmax pay2 pay3 gl lft; omega) pay3 pay2
  rw [Int.add_comm (y:Int) (x:Int)] at five
  have cm : (k:Int)-y-x = (k:Int)-x-y := by omega
  rw [cm] at rule
  have extra : 2*(t:Int) < (k:Int)+z+(cap (cap C B) J).length+(cap (cap E C) J).length+
      (cap (V C B E) J).length := by
    apply Int.lt_of_not_ge
    intro hn
    have bot := back.gl
    have ord := back.xy
    have ge := bb.rev
    have ng := bb.bot
    have ev := revZ cn en J
    apply bad
    exact Cover551.close (j:=(cap (cap C E) J).length) (o:=(cap (V C B E) J).length) un loc hb hc he hj good jy (congrArg (fun i : Nat => (i : Int)) xEq) (congrArg (fun i : Nat => (i : Int)) yEq)
      (congrArg (fun i : Nat => (i : Int)) zEq) rfl rfl rfl rfl (by clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four; omega) pay2 (by clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 rht five four; omega) (by clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four; omega)
  have tr := basic (un B hb).1 cn en good
  have lu : (U C B E).length + y + z = k := by have := (un C hc).2; clear xEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra; omega
  have lv : (V E B C).length + x + z = k := by have := (un E he).2; clear yEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra lu; omega
  have so := sizes (cap (V C B E) J) I
  have su := sizes (V C B E) J
  have sj : ((cap (cap (V C B E) J) I).length:Int) ≤ (cap (V C B E) J).length := by clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra tr lu lv su; omega
  have oj : ((cap (V C B E) J).length:Int) ≤ (k:Int)-y-z := by
    change (V C B E).length + y + z = k at lu
    clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra tr lv so sj; omega
  have sm : ((cap (cap (V C B E) J) I).length:Int) ≤ (k:Int)-y-z := by clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra tr lu lv so su; omega
  have si : ((cap (cap (V C B E) J) I).length:Int) ≤ (cap (U C B E) I).length := by
    have us : (U C B E).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup cn)
    have a : cap (cap (V C B E) J) I ⊆ cap (U C B E) I :=
      fun _ h => inc.mpr ⟨(inc.mp (inc.mp h).1).1,(inc.mp h).2⟩
    exact Int.ofNat_le.mpr ((nd (nd us)).length_le_of_subset a)
  obtain ⟨_,tJ,rJ⟩ := tracePair (un B hb).1 en cn (un J hj).1 jy
  have tv := sizes (U E B C) J
  change (U E B C).length + x + z = k at lv
  have Jn : ((cap E J).length:Int) ≤ (k:Int)-x-z+(cap (cap E C) J).length := by clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra tr lu so su sj oj sm si rJ; omega
  have Ja : ((cap B J).length:Int)+(cap (V C B E) J).length+(cap E J).length ≤ k := by
    have := (un J hj).2
    clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra tr lu lv so su sj oj sm si tJ tv Jn; omega
  by_cases fit : (k:Int)+y+(cap B J).length+(cap (cap E C) J).length ≤ 2*(t:Int)
  · have fort := four fit
    by_cases big : (k:Int)-x-y+1 ≤ (cap B I).length
    · have tI := (tracePair (un B hb).1 en cn (un I hi).1 iy).2.1
      have sv := sizes (U E B C) I
      have In' : ((cap E I).length:Int) ≤ (k:Int)-x-z+l := by clear xEq yEq zEq gz cg hmax ez ze jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra tr lu so su sj oj sm si tJ rJ tv Jn Ja fit fort big; omega
      have fitI := Finish.direct (m:=(cap B I).length) (n:=(cap E I).length) bb hmax hh rfl rule five extra fort sm qmax
        (.inl ⟨big,rfl⟩) (Int.ofNat_le.mpr pi) In' si rfl
      exact bad <| run un loc hb hc he hg hi good gx gd iy cg xEq yEq zEq gz iz (Int.le_refl _) fitI
    · have ll := bb.rev
      have t1 : ((cap (cap E C) J).length:Int) ≤ l := by clear xEq yEq zEq gz cg hmax ez ze iz jf pj pi qb hh qmax pay2 pay3 gl lft rht five four extra tr lu lv so su sj oj sm si tJ rJ tv Jn Ja fit fort; omega
      have fitJ := Finish.direct (m:=(cap B J).length) (n:=(cap E J).length) bb hmax hh rfl rule five extra fort sm qmax
        (.inr ⟨by clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra tr lu lv so su sj oj sm si tJ rJ tv Jn Ja fit fort; omega,rfl,qb,oj⟩) (Int.ofNat_le.mpr pj) (by clear xEq yEq zEq gz cg hmax ez ze iz jf rule pj pi qb hh qmax pay2 pay3 gl lft rht five four extra tr lu lv so su sj oj sm si tJ rJ tv Ja fit fort big; omega) sj rfl
      exact bad <| run un loc hb hc he hg hj good gx gd jy cg xEq yEq zEq gz t1 (Int.le_refl _) fitJ
  · have fitJ := Finish.residual (m:=(cap B J).length) (n:=(cap E J).length) bb hmax hh rfl rule five extra (Int.lt_of_not_ge fit) sj Ja
      ⟨rfl,qb,oj⟩ (Int.ofNat_le.mpr pj) Jn (Int.le_refl _) rfl
    exact bad <| run un loc hb hc he hg hj good gx gd jy cg xEq yEq zEq gz (Int.le_refl _)
      (Int.le_refl _) fitJ

#print axioms reverseStep
end Hyper.Switch13

-- ===== graph/Graph.lean =====
/-
Erdős #644. Contact graph and disjoint-neighborhood obstructions.
Keven Crick · kevencrick@icloud.com
-/
set_option maxHeartbeats 3000000
namespace Hyper.Pack7.Graph
variable {α : Type} [DecidableEq α] {H : List (List α)}
variable {k t d b : Nat} {A B C D : List α}

def Low (k t : Nat) (A B : List α) : Prop :=
  (cap A B).length + 2*t ≤ 2*k

/-- Any two contacts not exceeding b force an explicit lower bound on the third.
No emptiness of the triple intersection is needed. -/
theorem wedge (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (near : 5*k ≤ 6*t) (bound : b + 2*t ≤ 2*k)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H)
    (ab : (cap A B).length ≤ b) (ac : (cap A C).length ≤ b) :
    (cap B C).length + k + b > 2*t ∨ 3*(cap B C).length + 2*k > 4*t := by
  apply Classical.byContradiction
  intro no
  have u := inclen (un A ha).1 (un B hb).1
  have v := inclen (un A ha).1 (un C hc).1
  have w := inclen (un B hb).1 (un C hc).1
  apply bad
  by_cases l : (cap A B).length ≤ (cap B C).length
  · by_cases n : (cap A C).length ≤ (cap B C).length
    · exact improved un loc ha hb hc (by unfold Condition; omega)
    exact improved un loc hb ha hc (by unfold Condition; omega)
  by_cases n : (cap A C).length ≤ (cap A B).length
  · exact improved un loc hc ha hb (by unfold Condition; omega)
  exact improved un loc hb ha hc (by unfold Condition; omega)

theorem noTriangle (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (near : 5*k ≤ 6*t)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H)
    (ab : Low k t A B) (ac : Low k t A C) :
    ¬ Low k t B C := by
  unfold Low at ab ac ⊢
  have h := wedge un loc bad near (b:=2*k-2*t) (by omega) ha hb hc
    (by omega) (by omega)
  omega

theorem symmetry (un : Uniform H k) (ha : A ∈ H) (hb : B ∈ H)
    (h : Low k t A B) : Low k t B A := by
  unfold Low at *
  rw [inclen (un B hb).1 (un A ha).1]
  exact h

/-- Forbid m points of each edge using shared points first. The remaining
budget is available for a prescribed common avoidance set S. -/
theorem sharedAvoid (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (near : 5*k ≤ 6*t) (lim : t ≤ k)
    (ha : A ∈ H) (hb : B ∈ H) (S : List α)
    {m : Nat} (mk : m ≤ k) (stop : 3*k < 2*t+2*m)
    (budget : m + S.length ≤ t) (both : 2*m+S.length ≤ t+(cap A B).length) :
    ∃ R ∈ H, Low k t A R ∧ Low k t B R ∧ Miss S R := by
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  obtain ⟨da,la⟩ := un A ha
  obtain ⟨db,lb⟩ := un B hb
  let p := (cap A B).length
  let n := m - p
  have sym := inclen da db
  have sz := sizes A B
  have sz' := sizes B A
  obtain ⟨R,hr,r⟩ := av
    ((cap A B).take m ++ (diff A B).take n ++ (diff B A).take n ++ S)
    (by simp only [List.length_append,List.length_take]; unfold n p; omega)
  have msa : Miss ((diff A B).take n) R := fun x h => r x (by simp [h])
  have msb : Miss ((diff B A).take n) R := fun x h => r x (by simp [h])
  have ms : Miss ((cap A B).take m) R := fun x h => r x (by simp [h])
  have cap1 : (cap A R).length + m ≤ k ∧ (cap B R).length + m ≤ k := by
    by_cases e : m ≤ p
    · have dn : ((cap A B).take m).Nodup :=
        (List.take_sublist _ _).nodup (List.filter_sublist.nodup da)
      have ta : ((cap A B).take m).length ≤ (diff A R).length :=
        dn.length_le_of_subset (fun x hx =>
          indf.mpr ⟨(inc.mp (List.take_subset m _ hx)).1,ms x hx⟩)
      have tb : ((cap A B).take m).length ≤ (diff B R).length :=
        dn.length_le_of_subset (fun x hx =>
          indf.mpr ⟨(inc.mp (List.take_subset m _ hx)).2,ms x hx⟩)
      have ga := sizes A R
      have gb := sizes B R
      rw [List.length_take] at ta tb
      unfold p at e
      omega
    · have msc : Miss (cap A B) R := by
        rw [List.take_of_length_le (by unfold p at e; omega : (cap A B).length ≤ m)] at ms
        exact ms
      have na := boundTrace (A:=diff A B) (List.filter_sublist.nodup da)
        (by unfold n p; omega) msa
      have nb := boundTrace (A:=diff B A) (List.filter_sublist.nodup db)
        (by unfold n p; omega) msb
      rw [eraseFirst msc] at na
      rw [eraseFirst (swap msc)] at nb
      unfold n p at na nb
      omega
  have ag := Exchange.gap un loc bad near lim ha hr
  have bg := Exchange.gap un loc bad near lim hb hr
  exact ⟨R,hr,by unfold Low; omega, by unfold Low; omega,fun x h => r x (by simp [h])⟩

theorem common (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (near : 5*k ≤ 6*t) (lim : t ≤ k)
    (ha : A ∈ H) (hb : B ∈ H)
    (contact : 3*k+2 ≤ 3*t+(cap A B).length) :
    ∃ R ∈ H, Low k t A R ∧ Low k t B R := by
  have poss := sizes A B
  have la := (un A ha).2
  obtain ⟨R,r,a,b,_⟩ := sharedAvoid un loc bad near lim ha hb [] (m:=(3*k-2*t)/2+1)
      (by omega) (by omega) (by simp; omega) (by simp; omega)
  exact ⟨R,r,a,b⟩

def Seven (H : List (List α)) (k t : Nat) : Prop :=
  ∃ E ∈ H, ∃ R ∈ H, ∃ G ∈ H, ∃ B ∈ H, ∃ F ∈ H, ∃ S ∈ H, ∃ C ∈ H,
    Low k t E R ∧ Low k t R G ∧ Low k t G B ∧ Low k t B F ∧ Low k t F S ∧
    Low k t S C ∧ Low k t C E

def Proper (H : List (List α)) (k t : Nat) (color : List α → Bool) :=
  ∀ A ∈ H, ∀ B ∈ H, Low k t A B → color A ≠ color B

theorem seven {E G F : List α}
    (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (near : 5*k ≤ 6*t) (lim : t ≤ k)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H) (hf : F ∈ H)
    (ce : Low k t C E) (bg : Low k t B G) (bf : Low k t B F)
    (left : 3*k+2 ≤ 3*t+(cap E G).length)
    (right : 3*k+2 ≤ 3*t+(cap F C).length) : Seven H k t := by
  obtain ⟨R,hr,er,gr⟩ := common un loc bad near lim he hg left
  obtain ⟨S,hs,fs,cs⟩ := common un loc bad near lim hf hc right
  exact ⟨E,he,R,hr,G,hg,B,hb,F,hf,S,hs,C,hc,er,symmetry un hg hr gr,
    symmetry un hb hg bg,bf,fs,symmetry un hc hs cs,ce⟩

theorem oddCycle (walk : Seven H k t) (color : List α → Bool) :
    ¬ Proper H k t color := by
  rintro split
  obtain ⟨E,he,R,hr,G,hg,B,hb,F,hf,S,hs,C,hc,er,rg,gb,bf,fs,sc,ce⟩ := walk
  have a := split E he R hr er
  have b := split R hr G hg rg
  have c := split G hg B hb gb
  have d := split B hb F hf bf
  have e := split F hf S hs fs
  have f := split S hs C hc sc
  have g := split C hc E he ce
  have odd : ∀ a b c d e f g : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ f → f ≠ g → g ≠ a → False := by
    intro a b c d e f g
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> simp
  exact odd _ _ _ _ _ _ _ a b c d e f g

#print axioms wedge
#print axioms noTriangle
#print axioms sharedAvoid
#print axioms common
#print axioms seven
#print axioms oddCycle
end Hyper.Pack7.Graph

namespace Hyper.Pack7.Graph
variable {α : Type} [DecidableEq α] {H : List (List α)}
variable {k t : Nat} {A B C D : List α}

/-- A small bottleneck on a pivot forces a common point in every triple of
    edges entering the pivot only through the bottleneck. -/
theorem traceHelly (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (hd : D ∈ H)
    (S : List α) (cost : 2*S.length + k ≤ 2*t)
    (sb : cap A B ⊆ S) (sc : cap A C ⊆ S) (sd : cap A D ⊆ S) :
    ∃ p, p ∈ B ∧ p ∈ C ∧ p ∈ D := by
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  obtain ⟨E,he,me⟩ := av S (by omega)
  have len := (un E he).2
  obtain ⟨F,hf,mf⟩ := av (S ++ E.take (k/2))
    (by rw [List.length_append,List.length_take]; omega)
  obtain ⟨G,hg,mg⟩ := av (S ++ E.drop (k/2))
    (by rw [List.length_append,List.length_drop]; omega)
  have split : ∀ p ∈ E, p ∈ E.take (k/2) ∨ p ∈ E.drop (k/2) := by
    intro p hp
    apply List.mem_append.mp
    rw [List.take_append_drop]
    exact hp
  have usePair (x y : α) (xa : x ∈ A)
      (hit : ∀ W ∈ [A,B,C,D,E,F,G], x ∈ W ∨ y ∈ W) :
      y ∈ B ∧ y ∈ C ∧ y ∈ D := by
    by_cases xs : x ∈ S
    · have ey := (hit E (by simp)).resolve_left (me x xs)
      have fy := (hit F (by simp)).resolve_left (mf x (by simp [xs]))
      have gy := (hit G (by simp)).resolve_left (mg x (by simp [xs]))
      rcases split y ey with h|h
      · exact (mf y (by simp [h]) fy).elim
      · exact (mg y (by simp [h]) gy).elim
    exact ⟨(hit B (by simp)).resolve_left (fun z => xs (sb (inc.mpr ⟨xa,z⟩))),
      (hit C (by simp)).resolve_left (fun z => xs (sc (inc.mpr ⟨xa,z⟩))),
      (hit D (by simp)).resolve_left (fun z => xs (sd (inc.mpr ⟨xa,z⟩)))⟩
  obtain ⟨x,y,hit⟩ := liftLocal loc [A,B,C,D,E,F,G]
    (by simp [ha,hb,hc,hd,he,hf,hg]) (by simp) (by simp)
  rcases hit A (by simp) with h|h
  · exact ⟨y,usePair x y h hit⟩
  · exact ⟨x,usePair y x h (fun W hw => (hit W hw).symm)⟩

theorem disjointHelly (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬ TauLE H t) (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H) (hd : D ∈ H)
    (S : List α) (cost : 3*S.length + k ≤ 3*t)
    (sb : cap A B ⊆ S) (sc : cap A C ⊆ S) (sd : Miss A D) :
    ∃ p, p ∈ B ∧ p ∈ C ∧ p ∈ D := by
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  have len := (un D hd).2
  let r := (k+2)/3
  obtain ⟨E,he,me⟩ := av (S ++ D.take r)
    (by rw [List.length_append,List.length_take]; unfold r; omega)
  obtain ⟨F,hf,mf⟩ := av (S ++ (D.drop r).take r)
    (by rw [List.length_append,List.length_take]; unfold r; omega)
  obtain ⟨G,hg,mg⟩ := av (S ++ (D.drop r).drop r)
    (by rw [List.length_append,List.length_drop,List.length_drop]; unfold r; omega)
  have split : ∀ p ∈ D, p ∈ D.take r ∨ p ∈ (D.drop r).take r ∨ p ∈ (D.drop r).drop r := by
    intro p hp
    rw [← List.mem_append,← List.mem_append,List.take_append_drop,List.take_append_drop]
    exact hp
  have usePair (x y : α) (xa : x ∈ A)
      (hit : ∀ W ∈ [A,B,C,D,E,F,G], x ∈ W ∨ y ∈ W) :
      y ∈ B ∧ y ∈ C ∧ y ∈ D := by
    have dy := (hit D (by simp)).resolve_left (sd x xa)
    by_cases xs : x ∈ S
    · have ey := (hit E (by simp)).resolve_left (me x (by simp [xs]))
      have fy := (hit F (by simp)).resolve_left (mf x (by simp [xs]))
      have gy := (hit G (by simp)).resolve_left (mg x (by simp [xs]))
      rcases split y dy with h|h|h
      · exact (me y (by simp [h]) ey).elim
      · exact (mf y (by simp [h]) fy).elim
      · exact (mg y (List.mem_append_right _ h) gy).elim
    exact ⟨(hit B (by simp)).resolve_left (fun z => xs (sb (inc.mpr ⟨xa,z⟩))),
      (hit C (by simp)).resolve_left (fun z => xs (sc (inc.mpr ⟨xa,z⟩))),
      dy⟩
  obtain ⟨x,y,hit⟩ := liftLocal loc [A,B,C,D,E,F,G]
    (by simp [ha,hb,hc,hd,he,hf,hg]) (by simp) (by simp)
  rcases hit A (by simp) with h|h
  · exact ⟨y,usePair x y h hit⟩
  · exact ⟨x,usePair y x h (fun W hw => (hit W hw).symm)⟩

#print axioms disjointHelly
#print axioms traceHelly
end Hyper.Pack7.Graph

-- ===== shadow/Trace.lean =====
/- Erdős 644. [verified] Two-region trace forcing above five sixths.
   Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 3000000
namespace Hyper.Shadow
open Select
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {H : List (List α)} {B E L A P : List α}

/-- If the two retained lists have total size at least that needed for the
query, every choice admits a response with the claimed large trace. -/
theorem force (un : Uniform H k) (loc : LocalSets H 7) (bad : ¬TauLE H t)
    (hb : B ∈ H) (he : E ∈ H) (hl : L ∈ H)
    (good : Miss (cap B E) L) (near : 5*k ≤ 6*t)
    (inp : Stability.Inputs k t (cap E L).length (cap B E).length (cap B L).length)
    (an : A.Nodup) (pn : P.Nodup) (ad : A ⊆ D L B E) (px : P ⊆ cap E L)
    (scope : k + 2*(cap B L).length + 2*A.length ≤ 2*t)
    (cost : (cap B E).length + k ≤ t + (cap B L).length + A.length + P.length) :
    ∃ W ∈ H, Miss (cap B E) W ∧ diff (cap L W) B ⊆ A ++ P ∧
       2*t < k + (cap E L).length + (diff (cap L W) B).length := by
  have yy := Stability.lowerY inp
  have zz := (Stability.constraints inp).2
  have xz := Int.le_trans inp.yz inp.xy
  have lim := inp.limit
  have base : k + (cap E L).length ≤ t + (cap B E).length + (cap B L).length := by omega
  have ⟨bn,_⟩ := un B hb
  have ⟨en,_⟩ := un E he
  have ⟨ln,ll⟩ := un L hl
  have card := (basic ln bn en good).1
  have ap : A.length ≤ (cap (D L B E) A).length :=
    an.length_le_of_subset (fun p h => inc.mpr ⟨ad h,h⟩)
  have pp : P.length ≤ (cap (cap E L) P).length :=
    pn.length_le_of_subset (fun p h => inc.mpr ⟨px h,h⟩)
  have ca := sizes (D L B E) A
  have cp := sizes (cap E L) P
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  obtain ⟨W,hw,m⟩ := av (cap B E ++ diff (D L B E) A ++ diff (cap E L) P)
    (by simp only [List.length_append]; omega)
  have my : Miss (cap B E) W := fun p h => m p (by simp only [List.mem_append]; grind)
  have da : diff (diff (cap L W) B) E ⊆ A := by
    intro p h
    have g := m p
    simp only [List.mem_append,D,inc,indf] at h g
    grind
  have dn : (diff (diff (cap L W) B) E).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (nd ln))
  have capA := dn.length_le_of_subset da
  refine ⟨W,hw,my,?_,?_⟩
  · intro p h
    have g := m p
    simp only [List.mem_append,D,inc,indf] at h g ⊢
    grind
  · apply Nat.lt_of_not_ge
    intro no
    exact bad (Pivot.cover un loc hb he hl hw good my base (by omega) no (by omega))

/-- A common pair exclusion and witness edge for every admissible pair of
retained lists. The sets B,E,L are fixed before those choices. -/
theorem basis (un : Uniform H k) (loc : LocalSets H 7) (bad : ¬TauLE H t)
    (hk : 3 ≤ k) (near : 5*k+2 ≤ 6*t) (lim : t ≤ k) :
    ∃ B ∈ H, ∃ E ∈ H, ∃ L ∈ H, Miss (cap B E) L ∧
    Stability.Inputs k t (cap E L).length (cap B E).length (cap B L).length ∧
    k ≤ 3*(cap B E).length ∧
    ∀ A P : List α, A.Nodup → P.Nodup → A ⊆ D L B E → P ⊆ cap E L →
        k + 2*(cap B L).length + 2*A.length ≤ 2*t →
        (cap B E).length + k ≤ t + (cap B L).length + A.length + P.length →
        ∃ W ∈ H, Miss (cap B E) W ∧ diff (cap L W) B ⊆ A ++ P ∧
           2*t < k + (cap E L).length + (diff (cap L W) B).length := by
  obtain ⟨B,hb,L,hl,E,he,g,_,inp⟩ := Pack7.reduction un loc bad hk (.inl near) lim
  rw [inclen (un L hl).1 (un E he).1] at inp
  have good : Miss (cap B E) L := swap (turn g)
  have yy := Stability.lowerY inp
  refine ⟨B,hb,E,he,L,hl,good,inp,by omega,?_⟩
  intro A P an pn ad px scope cost
  exact force un loc bad hb he hl good (by omega) inp an pn ad px scope cost

#print axioms basis
#print axioms force
end Hyper.Shadow

-- ===== proof/Small.lean =====
/- The small exceptional rank. Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 3000000
namespace S19
open Stability
structure Inputs (k t x y z : Int) : Prop where
  big : k ≥ 3
  near : k=19 ∧ t=16
  exclude : ¬(x=11 ∧ y=1 ∧ z=1)
  limit : t ≤ k
  xy : x ≥ y
  yz : y ≥ z
  nz : z ≥ 0
  lex : 2*x+y ≤ 2*k-t+1
  middle : 2*y ≥ 2*t-k ∨ 3*x ≥ 4*t-2*k+1
  primary : ¬ Fits449 k t x y z
  ordinary : 2*x > k → x+y+z ≤ t → ∃ a b d : Int,
    0 ≤ a ∧ a ≤ k+x-t ∧ 2*x+b ≤ 2*k-t+1 ∧ 2*x+d ≤ 2*k-t+1 ∧
    ¬ Fits882 t x y z a b d
  targeted : x ≥ 1 → t+ x ≥ k+z+1 → 2*k+1 ≥ t+x+y → ∃ h a b : Int,
    0 ≤ h ∧ h < x ∧ x ≤ a ∧ a ≤ 2*k+1-t-x-y ∧ 0 ≤ b ∧ h+a+b ≤ k ∧
    (h+b ≥ x ∨ 2*x+h+b ≤ 2*k-t+1) ∧
    ¬ Fits449 k t a y h ∧ ¬ Fits2047 k t x y z h a b ∧ ¬ Fits448 k t x y z h a b

variable {k t x y z : Int}

theorem cap (H : Inputs k t x y z) : x < 3*t-2*k+y := by
  have := H.big
  have ne := H.exclude
  have hn := H.near
  have hl := H.lex
  have hy := H.yz
  have hz := H.nz
  apply Classical.byContradiction
  intro he
  obtain ⟨a,b,d,ha,ha1,hb,hd,N⟩ := H.ordinary (by omega) (by omega)
  apply N
  apply fit882 <;> omega

theorem lowerY (H : Inputs k t x y z) : 2*y ≥ 2*t-k := by
  have a0 := H.big
  have hn := H.near
  have hl := H.lex
  have hy := H.yz
  have hz := H.nz
  have hp := H.middle
  have ht := H.limit
  have cx := cap H
  apply Classical.byContradiction
  intro he
  have hi : 3*x ≥ 4*t-2*k+1 := by omega
  obtain ⟨h,a,b,h0,h1,a0',a1,b0,all,gap,_,N,_⟩ := H.targeted (by omega) (by omega) (by omega)
  have el : h+k+b+2*x ≤ 3*t := by omega
  clear gap
  apply N
  apply fit2047 <;> omega

theorem constraints (H : Inputs k t x y z) :
    z ≤ x+y-3*t+2*k-1 ∧
    (z ≥ x-k+t ∨ z ≥ 5*t-4*k+x-y+1) := by
  have hk := H.big
  have hn := H.near
  have hl := H.lex
  have hx := H.xy
  have hy := H.yz
  have hz := H.nz
  have lo := lowerY H
  have up : z ≤ x+y-3*t+2*k-1 := by
    apply Classical.byContradiction
    intro he
    apply H.primary
    apply fit449 <;> omega
  refine ⟨up, ?_⟩
  by_cases hz0 : z ≥ x-k+t
  · exact .inl hz0
  right
  obtain ⟨h,a,b,h0,h1,a0,a1,b0,all,_,N,_,M⟩ := H.targeted (by omega) (by omega) (by omega)
  have hsmall : h ≤ 4*k-4*t-x := by
    apply Classical.byContradiction
    intro he
    by_cases yh : y ≥ h
    · apply N
      apply fit449 <;> omega
    have fp : Fits449 k t a h y := by
      apply fit449 <;> omega
    exact N (mirror449 fp)
  apply Classical.byContradiction
  intro he
  apply M
  apply fit448 <;> omega

theorem fail (H : Inputs 19 16 x y z) : False := by
  have := H.lex
  have := H.xy
  have := constraints H
  omega
#print axioms fail
end S19

-- ===== proof/Last19.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] Five anchors and two final queries at rank nineteen. -/
set_option maxHeartbeats 4000000
namespace Hyper.Back
open Extraction Hyper.CoverH
variable {α : Type} [DecidableEq α] {H : List (List α)}
variable {U V W D T : List α}

omit [DecidableEq α] in
private theorem sole19 {X : List α} {p q : α}
    (sz : X.length ≤ 1) (a : p ∈ X) (b : q ∈ X) : p = q := by
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem a
  obtain ⟨j,hj,ej⟩ := List.getElem_of_mem b
  have h : i = j := by omega
  subst j
  exact ei.symm.trans ej

private theorem side19 (uw : (cap U W).length ≤ 1) (dv : (cap D V).length ≤ 1)
    (ut : (cap U T).length ≤ 1) (me : Miss (cap (cap V W) D) T) :
    ∃ K : α → Prop, Small K 1 ∧
      ∀ p q, p ∈ U → q ∈ D → q ∈ V → (p ∈ W ∨ q ∈ W) → (p ∈ T ∨ q ∈ T) → K p := by
  by_cases shared : ∃ i, i ∈ cap (cap V W) D
  · obtain ⟨i,hi⟩ := shared
    refine ⟨_, (sizeOfList (cap U T)).weaken (by omega), ?_⟩
    intro p q hp hq hqv _ hit
    have h : q = i := sole19 dv (inc.mpr ⟨hq,hqv⟩)
      (inc.mpr ⟨(inc.mp hi).2,(inc.mp (inc.mp hi).1).1⟩)
    subst q
    exact inc.mpr ⟨hp,hit.resolve_right (me i hi)⟩
  · refine ⟨_, (sizeOfList (cap U W)).weaken (by omega), ?_⟩
    intro p q hp hq hqv hit _
    exact inc.mpr ⟨hp,hit.resolve_right (fun hh =>
      shared ⟨q,inc.mpr ⟨inc.mpr ⟨hqv,hh⟩,hq⟩⟩)⟩

private theorem finish19 {p q : α} {K F G : α → Prop}
    (gu : Miss (cap U V) W) (gv : Miss (cap U D) V) (gw : Miss (cap U D) W)
    (mt : Miss (cap U D) T)
    (side : ∀ p q, p ∈ U → q ∈ D → q ∈ V → (p ∈ W ∨ q ∈ W) → (p ∈ T ∨ q ∈ T) → K p)
    (sp : ∀ i, i ∈ cap (cap V W) T → F i ∨ G i)
    (hu : p ∈ U ∨ q ∈ U) (hv : p ∈ V ∨ q ∈ V) (hw : p ∈ W ∨ q ∈ W)
    (hd : p ∈ D ∨ q ∈ D) (ht : p ∈ T ∨ q ∈ T) :
    ((p ∈ cap U D ∨ F p ∨ p ∈ cap U V ∨ p ∈ cap D W) ∧
     (q ∈ cap U D ∨ F q ∨ q ∈ cap U V ∨ q ∈ cap D W)) ∨
    ((p ∈ cap U D ∨ G p ∨ p ∈ cap D V ∨ K p) ∧
     (q ∈ cap U D ∨ G q ∨ q ∈ cap D V ∨ K q)) := by
  have a := gu p
  have b := gu q
  have c := gv p
  have d := gv q
  have e := gw p
  have f := gw q
  have g := mt p
  have h := mt q
  have s := side p q
  have r := side q p
  have u := sp p
  have v := sp q
  clear gu gv gw mt side sp
  simp only [inc] at *
  grind

theorem last19 (loc : LocalSets H 7)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (hd : D ∈ H) (ht : T ∈ H)
    (gu : Miss (cap U V) W) (gv : Miss (cap U D) V) (gw : Miss (cap U D) W)
    (uv : (cap U V).length ≤ 1) (uw : (cap U W).length ≤ 1)
    (dv : (cap D V).length ≤ 1) (dw : (cap D W).length ≤ 1)
    (ut : (cap U T).length ≤ 1) (ud : (cap U D).length ≤ 11)
    (vwt : (cap (cap V W) T).length ≤ 6)
    (mt : Miss (cap U D) T) (me : Miss (cap (cap V W) D) T) :
    TauLE H 16 := by
  apply Classical.byContradiction
  intro neg
  obtain ⟨K,hK,side⟩ := side19 uw dv ut me
  obtain ⟨F,G,hF,hG,sp⟩ := (sizeOfList (cap (cap V W) T)).two
    (show (0:Int) ≤ 3 by decide) (show (0:Int) ≤ 3 by decide) (by omega)
  have c1 := (sizeOfList (cap U D)).add (hF.add
    ((sizeOfList (cap U V)).add (sizeOfList (cap D W))))
  have c2 := (sizeOfList (cap U D)).add (hG.add
    ((sizeOfList (cap D V)).add hK))
  obtain ⟨P,hP,mP⟩ := Extraction.avoid neg (c1.weaken (by omega))
  obtain ⟨Q,hQ,mQ⟩ := Extraction.avoid neg (c2.weaken (by omega))
  have mem (X : List α) (h : X ∈ H) : Member H (fun p => p ∈ X) :=
    ⟨X,h,fun _ => Iff.rfl⟩
  obtain ⟨p,q,u,v,w,d,t,r,s⟩ :=
    Extraction.seven loc (mem U hu) (mem V hv) (mem W hw) (mem D hd) (mem T ht) hP hQ
  rcases finish19 gu gv gw mt side sp u v w d t with ⟨a,b⟩ | ⟨a,b⟩
  · exact r.elim (mP p a) (mP q b)
  · exact s.elim (mQ p a) (mQ q b)

#print axioms last19
end Hyper.Back

-- ===== proof/Select19.lean =====
/- Erdős #644. A fourth edge at rank 19.
   Keven Crick · kevencrick@icloud.com -/
namespace Hyper.Nineteen
open Pack7
variable {α : Type} [DecidableEq α] {H : List (List α)} {U V W : List α}

theorem select19 (un : Uniform H 19) (av : Avoid H 16)
    (hu : U ∈ H) (hv : V ∈ H) (hw : W ∈ H) (good : Miss (cap U V) W)
    (uv : (cap U V).length = 1) (uw : (cap U W).length = 1)
    (vw : (cap V W).length = 11) :
    ∃ D ∈ H, Miss (cap U D) V ∧ Miss (cap U D) W ∧
      (cap U D).length ≤ 11 ∧ (cap V D).length ≤ 10 := by
  obtain ⟨du,lu⟩ := un U hu
  obtain ⟨dv,lv⟩ := un V hv
  have dims := tripleSizes du dv (un W hw).1 good
  rw [vw] at dims
  have sv := sizes V U
  have vu := inclen dv du
  obtain ⟨D,hd,miss⟩ := av
    (cap U V ++ cap U W ++ (one U V W).take 6 ++ (diff V U).take 8)
    (by simp only [List.length_append,List.length_take]; omega)
  have a : Miss (cap U V) D := fun p hp => miss p (by simp [hp])
  have b : Miss (cap U W) D := fun p hp => miss p (by simp [hp])
  have j : Miss (cap (diff U V) W) D := fun p hp =>
    b p (inc.mpr ⟨(indf.mp (inc.mp hp).1).1,(inc.mp hp).2⟩)
  have u : Miss ((one U V W).take 6) D := fun p hp => miss p (by simp [hp])
  have v : Miss ((diff V U).take 8) D := fun p hp => miss p (by simp [hp])
  have cu := boundTrace (A:=one U V W) (one_nd W du) (by omega) u
  have cv := boundTrace (A:=diff V U) (List.filter_sublist.nodup dv) (by omega) v
  rw [show cap (one U V W) D = cap (diff U V) D from eraseFirst j,eraseFirst a] at cu
  rw [eraseFirst (swap a)] at cv
  exact ⟨D,hd,swap (turn a),swap (turn b),by omega,by omega⟩

#print axioms select19
end Hyper.Nineteen

-- ===== proof/Ask19.lean =====
/- Keven Crick · kevencrick@icloud.com
   [verified] A sixteen-point query at rank nineteen.
-/
namespace Hyper.Nineteen
variable {α : Type} [DecidableEq α]
variable {H : List (List α)} {U V W D : List α}

theorem ask19 (un : Uniform H 19) (av : Avoid H 16)
    (hu : U ∈ H) (hv : V ∈ H) (_hw : W ∈ H) (hd : D ∈ H)
    (ud : (cap U D).length ≤ 11)
    (vw : (cap V W).length = 11)
    (dv : (cap D V).length ≤ 1) :
    ∃ T ∈ H, Miss (cap U D) T ∧ Miss (cap (cap V W) D) T ∧
      (cap (cap V W) T).length ≤ 6 ∧ (cap U T).length ≤ 10 := by
  obtain ⟨nu,lu⟩ := un U hu
  have nv : (cap V W).Nodup := Select.nd (un V hv).1
  have le : (cap (cap V W) D).length ≤ (cap D V).length := by
    rw [inclen nv (un D hd).1]
    apply List.Nodup.length_le_of_subset (Select.nd (un D hd).1)
    intro v h
    exact inc.mpr ⟨(inc.mp h).1,(inc.mp (inc.mp h).2).1⟩
  obtain ⟨T,ht,_,mu,mv,up,vp⟩ :=
    Select.chooseF (X:=[]) (G:=D) (f:=8) (l:=6) av nu nv
      (by omega) (by omega) (by simp only [List.length_nil]; omega)
  exact ⟨T,ht,mu,mv,vp,by omega⟩

#print axioms ask19
end Hyper.Nineteen

-- ===== proof/Rare.lean =====
/- The only possible profile at (k,t) = (19,16).
   Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 2000000
namespace Hyper.Nineteen
open Pack7 Select
variable {α : Type} [DecidableEq α] {H : List (List α)} {U V W D : List α}

theorem rare (un : Uniform H 19) (loc : LocalSets H 7) (bad : ¬TauLE H 16) :
    ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H, Miss (cap U V) W ∧
    (cap V W).length = 11 ∧ (cap U W).length = 1 ∧ (cap U V).length = 1 ∧
    Early H 11 1 := by
  have av := avoid_of_not (fun h : Bound H 16 => bad (liftBound h))
  obtain ⟨U,hu,V,hv,W,hw,good,xy,yz,best⟩ := earliest un av (by decide) (by decide)
  have mid := middle un loc hu hv hw good xy yz
  have m : 2*((cap U W).length : Int) ≥ 2*16-19 ∨
      3*((cap V W).length : Int) ≥ 4*16-2*19+1 := by
    apply Classical.byContradiction
    intro h
    apply bad
    obtain ⟨S,d,l,hit⟩ := mid
    exact ⟨S,d,by omega,hit⟩
  have pos : 0 < (cap V W).length := by omega
  have g := (tripleSizes (un U hu).1 (un V hv).1 (un W hw).1 good).2.2
  rw [(un W hw).2] at g
  have lex := pairBarrier un av best pos hu hw (by omega) (.inl (by omega))
  have le : (cap V W).length ≤ 16 := by omega
  have local7 := liftLocal loc
  by_cases eq : (cap V W).length = 11 ∧ (cap U W).length = 1 ∧ (cap U V).length = 1
  · rw [eq.1,eq.2.1] at best
    exact ⟨U,hu,V,hv,W,hw,good,eq.1,eq.2.1,eq.2.2,best⟩
  exfalso
  apply S19.fail (x:=(cap V W).length) (y:=(cap U W).length) (z:=(cap U V).length)
  exact ⟨by decide,by decide,by omega,by decide,by omega,by omega,by omega,by omega,m,
    no449 un local7 av hu hv hw good,
    ordinary un local7 av hu hv hw good best le (by decide),
    targeted un local7 av hu hv hw good best le⟩

theorem tiny (un : Uniform H 19) (av : Avoid H 16) (best : Early H 11 1)
    (hu : U ∈ H) (hv : V ∈ H) (a : (cap U V).length ≤ 10) :
    (cap U V).length ≤ 1 := by
  have := pairBarrier un av best (by decide) hu hv (by omega) (.inr (by omega))
  omega

theorem other (un : Uniform H 19) (av : Avoid H 16) (best : Early H 11 1)
    (hv : V ∈ H) (hw : W ∈ H) (hd : D ∈ H)
    (vw : (cap V W).length = 11) (dv : (cap D V).length ≤ 1) :
    (cap D W).length ≤ 1 := by
  have wn := (un W hw).1
  have a : (cap W D) ⊆ (diff W V ++ cap D V) := by
    intro i h
    simp only [inc,indf,List.mem_append] at h ⊢
    grind
  have m := (nd wn).length_le_of_subset a
  rw [List.length_append] at m
  have p := sizes W V
  have wv := inclen wn (un V hv).1
  have dw := inclen wn (un D hd).1
  have := (un W hw).2
  exact tiny un av best hd hw (by omega)
#print axioms rare
end Hyper.Nineteen

-- ===== proof/Rank19.lean =====
/- Exceptional rank, complete query proof. Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 1200000
namespace Hyper.Nineteen
theorem exactCap {α : Type} [DecidableEq α] {H : List (List α)}
    (un : Uniform H 19) (loc : LocalSets H 7) : TauLE H 16 := by
  apply Classical.byContradiction
  intro bad
  have av := avoid_of_not (fun h : Bound H 16 => bad (liftBound h))
  obtain ⟨U,hu,V,hv,W,hw,good,vw,uw,uv,early⟩ := rare un loc bad
  obtain ⟨D,hd,gv,gw,ud,vd⟩ := select19 un av hu hv hw good uv uw vw
  have dv := tiny un av early hd hv (by rw [inclen (un D hd).1 (un V hv).1]; exact vd)
  have dw := other un av early hv hw hd vw dv
  obtain ⟨T,ht,mt,me,vwt,ut⟩ := ask19 un av hu hv hw hd ud vw dv
  exact bad (Back.last19 loc hu hv hw hd ht good gv gw (by omega) (by omega) dv dw
    (tiny un av early hu ht ut) ud vwt mt me)
#print axioms exactCap
end Hyper.Nineteen

-- ===== proof/Result.lean =====
/- Uniform finite and arbitrary-ground-set statements.
Keven Crick · kevencrick@icloud.com -/
set_option maxHeartbeats 3000000
namespace Hyper.Switch13
open Select Pack7
variable {α : Type} [DecidableEq α] {H : List (List α)} {k t : Nat}

theorem finite (un : Uniform H k) (loc : LocalSets H 7) (hk : 2 ≤ k)
    (rate : 16*k ≤ 19*t) : TauLE H t := by
  by_cases old : (59*k+69+2*(k%2))/70 ≤ t
  · obtain ⟨X,d,l,h⟩ := Hyper.Round11.unrestricted un loc hk
    exact ⟨X,d,Nat.le_trans l old,h⟩
  have ceilt : 70*(t:Int) ≤ 59*(k:Int)+1 := by omega
  have big : k ≥ 3 := by omega
  by_cases sk : k = 19
  · subst k
    obtain ⟨X,d,l,h⟩ := Nineteen.exactCap un loc
    exact ⟨X,d,by omega,h⟩
  have near : 6*t ≥ 5*k+2 := by
    by_cases hi : 16*k+1 ≤ 19*t
    · omega
    by_cases r : k-t ≥ 2 <;> omega
  have lim : t ≤ k := by omega
  apply Classical.byContradiction
  intro bad
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  obtain ⟨C,hc,E,he,B,hb,good,early,inp,wk⟩ := Back.reduction2 un loc bad big (.inl near) lim
  have base := Front.base inp (by omega)
  obtain ⟨g,r,f,cc⟩ := Front.existChoice k t (cap E B).length (cap C B).length (cap C E).length
  obtain ⟨G,hg,gx,gd,gz,cg,hh,ng,fw⟩ := Fwd.close un loc av hb hc he good rfl rfl rfl early base cc bad
  obtain ⟨l,r',f',cc'⟩ := R11.existChoice k t (cap C B).length (cap E B).length (cap C E).length
  have back : Back.Base k t (cap C B).length (cap E B).length (cap C E).length :=
    ⟨base.big,by omega,ceilt,base.xy,base.lo,base.lex,by have := base.up; omega,ng,by omega⟩
  have bb : Finish.Base k t (cap E B).length (cap C B).length (cap C E).length g l := by
    have := cc.first
    have := cc'.first
    have := base.xy
    exact ⟨by omega,by omega,by omega,base.xy,base.lex,base.lo,by have := base.up; omega,by omega,by omega,by omega,fw⟩
  exact reverseStep un loc bad hb hc he hg good gx gd rfl rfl rfl gz cg (by omega) wk back cc' bb

#print axioms finite
end Hyper.Switch13

theorem erdos644_bound_16_19 {α : Type} {k : Nat} (hk : 2 ≤ k)
    (H : (α → Prop) → Prop)
    (rank : ∀ A, H A → ∃ L : List α, L.Nodup ∧ L.length = k ∧ ∀ p, A p ↔ p ∈ L)
    (local7 : ∀ e : Fin 7 → α → Prop, (∀ i, H (e i)) →
      ∃ p q : α, ∀ i, e i p ∨ e i q) :
    ∃ X : List α, X.Nodup ∧ 19 * X.length ≤ 16*k+18 ∧ ∀ A, H A → ∃ p ∈ X, A p := by
  classical
  have h : Hyper.Arbitrary.Transversal H ((16*k+18)/19) :=
    Hyper.Arbitrary.transfer rank local7 (fun _ un loc => Hyper.Switch13.finite un loc hk (by omega))
  obtain ⟨X,d,l,a⟩ := h
  exact ⟨X,d,by omega,a⟩
#print erdos644_bound_16_19
#print axioms erdos644_bound_16_19

-- ===== entropy/VCZ =====
/- Finite sharpening for the two projections in VC.md.
   Append after the Round 11 reference section, dropping import Base. -/
set_option maxHeartbeats 6000000
namespace Hyper.Entropy14
open Select Pack7 Stability
variable {α : Type} [DecidableEq α]
variable {k t x y z : Nat} {B C E : List α} {H : List (List α)}

theorem sharpen (un : Uniform H k) (loc : LocalSets H 7) (bad : ¬ TauLE H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Early H x y) (inp : Inputs k t x y z) (near : 5*k+2 ≤ 6*t) :
    x+t ≤ k+z := by
  apply Classical.byContradiction
  intro no
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  have mid := lowerY inp
  have xy := inp.xy
  have lim := inp.limit
  have bot := (constraints inp).2.resolve_left (by omega)
  let r := t+x-(k+z+1)
  let Q := cap C B ++ D B C E ++ cap C E ++ (cap E B).take 1 ++ (U C B E).take r
  obtain ⟨G,hg,m⟩ := av Q (by simp only [Q,List.length_take,List.length_append]; unfold r; omega)
  have gx : Miss (cap C B) G := fun a h => m a (by simp [Q,h])
  have gd : Miss (D B C E) G := fun a h => m a (by simp [Q,h])
  have gz : Miss (cap C E) G := fun a h => m a (by simp [Q,h])
  have gy : Miss ((cap E B).take 1) G := fun a h => m a (by simp [Q,h])
  have gu : Miss ((U C B E).take r) G := fun a h => m a (by simp [Q,h])
  obtain ⟨ag,bg,_⟩ := tracePair bn cn en (un G hg).1 gx
  have z0 := disjoint gz
  have d0 := disjoint gd
  have yn := boundTrace (nd en) (by omega) gy
  have nu : (U C B E).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup cn)
  have un' := boundTrace nu (by unfold r; omega) gu
  unfold r at un'
  have hx := early B hb C hc G hg (swap gx) (.inl (by rw [inclen bn cn]; omega)) (by omega)
  have ne := no449 un (liftLocal loc) av hb hg hc (swap (turn (swap gx)))
  rw [inclen bn cn, yEq, inclen (un G hg).1 cn] at ne
  have small : (cap B G).length + x + 4*t ≤ 4*k := by
    apply Classical.byContradiction
    intro no'
    apply ne
    by_cases swapper : y ≥ (cap B G).length
    · apply fit449 <;> omega
    · apply mirror449
      apply fit449 <;> omega
  let f := x-(cap B G).length
  let j := y+(cap B G).length+z-t
  obtain ⟨F,hf,fx,fy,fz,_,jf⟩ := chooseF (X:=cap C B) (Y:=cap E B) (Z:=cap C E) (G:=G) (f:=f) (l:=j) av
    (nd en) (nd cn) (by unfold f; omega) (by unfold j; omega) (by unfold f j; omega)
  obtain ⟨b0,c0,e0,f0,g0⟩ := selectedMembers hb hc he hf hg
  obtain ⟨v5,_,miss⟩ := selectedValid good fx gx gd fy fz
  obtain ⟨X,Y,_,U0,_,O,J,GZ,_,_,D0⟩ := selectedSmall B C E F G
  have vu := sizes (V E B C) F
  unfold j at jf
  apply bad
  exact Extraction.five (s:=cells B C E F G) loc b0 c0 e0 f0 g0 v5 miss
    X Y O U0 J GZ D0 (by omega) (by omega) (.inl (by omega))
#print axioms sharpen
end Hyper.Entropy14

namespace Hyper.Entropy14
open Select Pack7
variable {α : Type} [DecidableEq α]
variable {k t x y z : Nat} {B C E : List α} {H : List (List α)}

theorem anchors (un : Uniform H k) (loc : LocalSets H 7) (bad : ¬ TauLE H t)
    (hk : 3 ≤ k) (near : 5*k+2 ≤ 6*t) (lim : t ≤ k) :
    ∃ C ∈ H, ∃ E ∈ H, ∃ B ∈ H, Miss (cap C E) B ∧
    Early H (cap E B).length (cap C B).length ∧
    Stability.Inputs k t (cap E B).length (cap C B).length (cap C E).length ∧
    (cap E B).length + t ≤ k + (cap C E).length := by
  obtain ⟨C,hc,E,he,B,hb,good,early,inp⟩ := reduction un loc bad hk (.inl near) lim
  exact ⟨C,hc,E,he,B,hb,good,early,inp,sharpen un loc bad hb hc he good rfl rfl rfl early inp near⟩

theorem petal (un : Uniform H k) (bad : ¬ TauLE H t)
    (hb : B ∈ H) (hc : C ∈ H) (hy : (cap C B).length = y)
    (early : Early H x y) (hx : 1 ≤ x) (fit : x+y ≤ k)
    {P : List α} (ndp : P.Nodup) (sub : P ⊆ diff B C)
    (size : P.length + t + x + y = 2*k+1) :
    ∃ W ∈ H, Miss (cap C B) W ∧ cap B W ⊆ P ∧ x ≤ (cap B W).length := by
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  have db := sizes B C
  have dc := sizes C B
  have sym := inclen bn cn
  have cov : (cap (diff B C) P).length = P.length := by
    apply cardtrans (nd (List.filter_sublist.nodup bn)) ndp
    intro i
    exact ⟨fun h => (inc.mp h).2, fun h => inc.mpr ⟨sub h,h⟩⟩
  have split := sizes (diff B C) P
  let l := k-y-x+1
  obtain ⟨W,hw,miss⟩ := av (cap C B ++ diff (diff B C) P ++ (diff C B).take l)
    (by simp only [List.length_append,List.length_take]; unfold l; omega)
  have mx : Miss (cap C B) W := fun i h => miss i (by simp [h])
  have mt : Miss ((diff C B).take l) W := fun i h => miss i (by simp [h])
  have sm := boundTrace (A:=diff C B) (List.filter_sublist.nodup cn) (by unfold l; omega) mt
  rw [eraseFirst mx] at sm
  unfold l at sm
  refine ⟨W,hw,mx,?_,early C hc B hb W hw mx (.inl (by omega)) (by omega)⟩
  intro i hi
  have h := inc.mp hi
  have out : i ∉ C := fun c => mx i (inc.mpr ⟨c,h.1⟩) h.2
  apply Classical.byContradiction
  intro neg
  have hd := indf.mpr ⟨indf.mpr ⟨h.1,out⟩,neg⟩
  exact miss i (by simp [hd]) h.2
#print axioms anchors
#print axioms petal
end Hyper.Entropy14

-- ===== Arith14 =====
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
namespace FourTests
def Initial (k t x y z : Int) : Prop :=
  3 ≤ k ∧ 44*t ≥ 37*k ∧ 19*t ≤ 16*k-1 ∧ x ≥ y ∧ y ≥ z ∧ z ≥ 0 ∧
  2*x+y ≤ 2*k-t+1 ∧ 2*y ≥ 2*t-k ∧ z ≤ x+y+2*k-3*t-1 ∧
  (z ≥ x+t-k ∨ z ≥ 5*t-4*k+x-y+1)

def Response (k t x y z h c a p q i j o : Int) : Prop :=
  let g := k-t+z-x+1
  1 ≤ g ∧ 0 ≤ h ∧ h ≤ 4*(k-t)-x ∧ x ≤ c ∧ c ≤ k-y-z+g ∧
  h ≤ y+c-3*t+2*k-1 ∧ a ≤ k-x-z ∧ a+h+c ≤ k ∧ 0 ≤ j ∧
  (j ≤ g ∨ j ≤ y+z+h-t) ∧ x ≤ p ∧ p ≤ k-y-z+j ∧ 0 ≤ i ∧ i ≤ q ∧
  q ≤ 3*k-3*t-z+j-1 ∧ q+p+o ≤ k ∧ o ≤ k-x-z ∧
  2*t < x+y+a+(k-y-z)+2*g+j+q-i ∧ 2*t < x+y+o+(k-y-z)+2*g+j+q-i ∧
  2*t < k+z+i+j+o ∧ (3*t < 2*k+i+2*j+o ∨ 2*t < k+x+q+j)

def Blocked (k t x y z h a m n e r : Int) : Prop :=
  let g := k-t+z-x+1
  let v := k-x-z
  let b := y+a+2*g+h+3*k-x-4*t
  let w := 6*t-5*k-g
  let l := t-x-(k-y-z)-g-r
  k+n > t+x+m ∨ m+v > t ∨ k+n+b > 2*t ∨ k+2*m > 2*t ∨
  w < 0 ∨ k-n-e-w+v > t ∨ 2*k-m-e-w+b > 2*t ∨ 3*k-2*n-2*e-2*w > 2*t ∨
  l < 0 ∨ k-n-e-l+v > t ∨ 2*k-m-e-l+b > 2*t ∨ 3*k-2*n-2*e-2*l > 2*t

theorem kill0 {k t x y z Aa Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u26z0 : Ao ≤ k-x-z)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z0 : k+Ap > t+y+Aq) : False := by
  omega

theorem kill1 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill2 {k t x y z Ah Aq Aj Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill3 {k t x y z Bh Bc Bj : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u39z0 : 0 ≤ Bj)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u52z0 : k+Bc > t+x+Bh) : False := by
  omega

theorem kill4 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill5 {k t x y z Bh : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u7z0 : 2*y ≥ 2*t - k)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u52z1 : Bh+(k-x-z) > t) : False := by
  omega

theorem kill6 {k t x y z Ah Ac Aa Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill7 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u34z0 : y ≤ Bc)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z5 : k-Bc-Ba-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill8 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill9 {k t x y z : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u52z4 : (6*t-5*k-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill10 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill11 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill12 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill13 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill14 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill15 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z4 : (6*t-5*k-(k-t+z-y+1)) < 0) : False := by
  omega

theorem kill16 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill17 {k t y Bh : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u7z0 : 2*y ≥ 2*t - k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u52z3 : k+2*Bh > 2*t) : False := by
  omega

theorem kill18 {k t x y z : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u52z8 : (t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) < 0) : False := by
  omega

theorem kill19 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z8 : (t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill20 {k t x y z Ah Ac Aa Bh Bc Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill21 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill22 {k t x y z Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u34z0 : y ≤ Bc)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill23 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill24 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill25 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill26 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z1 : Ah+(k-y-z) > t) : False := by
  omega

theorem kill27 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z3 : k+2*Ah > 2*t) : False := by
  omega

theorem kill28 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill29 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill30 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill31 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z1 : Ah+(k-y-z) > t) : False := by
  omega

theorem kill32 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z3 : k+2*Ah > 2*t) : False := by
  omega

theorem kill33 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z8 : (t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill34 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z4 : (6*t-5*k-(k-t+z-y+1)) < 0) : False := by
  omega

theorem kill35 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill36 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill37 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u34z0 : y ≤ Bc)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u43z0 : 0 ≤ Bi)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill38 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u34z0 : y ≤ Bc)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z5 : k-Bc-Ba-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill39 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill40 {k t x y z Ah Ac Aa Aq Aj Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill41 {k t x y z Aq Aj : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj) : False := by
  omega

theorem kill42 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill43 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z5 : k-Bc-Ba-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill44 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill45 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill46 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bc Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u52z0 : k+Bc > t+x+Bh)
    (u55z2 : k+Ap+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill47 {k t x y z Aa Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z10 : 2*k-Aq-Ao-(t-y-(k-x-z)-(k-t+z-y+1)-Aj)+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill48 {k t x y z Aq Aj Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z1 : Aq+(k-y-z) > t) : False := by
  omega

theorem kill49 {k t x y z Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z4 : (6*t-5*k-(k-t+z-y+1)) < 0) : False := by
  omega

theorem kill50 {k t x y z Aj Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z8 : (t-y-(k-x-z)-(k-t+z-y+1)-Aj) < 0) : False := by
  omega

theorem kill51 {k t x y z Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u22z0 : 0 ≤ Ai)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u28z0 : 2*t < x+y+Ao+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z5 : k-Ap-Ao-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill52 {k t x y z Aa Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u23z0 : Ai ≤ Aq)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z7 : 3*k-2*Ap-2*Ao-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill53 {k t x y z Aa Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z0 : k+Bc > t+x+Bh)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z6 : 2*k-Aq-Ao-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill54 {k t x y z Aq Aj Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z3 : k+2*Aq > 2*t) : False := by
  omega

theorem kill55 {k t x y z Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u28z0 : 2*t < x+y+Ao+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z11 : 3*k-2*Ap-2*Ao-2*(t-y-(k-x-z)-(k-t+z-y+1)-Aj) > 2*t) : False := by
  omega

theorem kill56 {k t x y z Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u28z0 : 2*t < x+y+Ao+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z9 : k-Ap-Ao-(t-y-(k-x-z)-(k-t+z-y+1)-Aj)+(k-y-z) > t) : False := by
  omega

theorem kill57 {k t x y z Ah Aa Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill58 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u26z0 : Ao ≤ k-x-z)
    (u28z0 : 2*t < x+y+Ao+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill59 {k t x y z Ac Aa Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u13z0 : x ≤ Ac)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill60 {k t x y z Ah Ac Aa Ap Aj Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u21z0 : Ap ≤ k-y-z+Aj)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z0 : k+Ac > t+y+Ah)
    (u55z2 : k+Ap+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill61 {k t x y z Ah Ac Aa Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z0 : k+Ac > t+y+Ah)
    (u55z6 : 2*k-Aq-Ao-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill62 {k t x y z Ac Aa Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u13z0 : x ≤ Ac)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill63 {k t x y z Ah Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z3 : k+2*Ah > 2*t) : False := by
  omega

theorem kill64 {k t x y z Ac Aa Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u13z0 : x ≤ Ac)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill65 {k t x y z Ac Aa Ap Aq Ai Aj Ao Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u13z0 : x ≤ Ac)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill66 {k t x y z Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z4 : (6*t-5*k-(k-t+z-y+1)) < 0) : False := by
  omega

theorem kill67 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill68 {k t x y z Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z8 : (t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill69 {k t x y z Ah Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z1 : Ah+(k-y-z) > t) : False := by
  omega

theorem kill70 {k t x y z Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u34z0 : y ≤ Bc)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill71 {k t x y z Aa Ap Aq Ai Aj Ao Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t) : False := by
  omega

theorem kill72 {k t x y z Aa Ap Aq Ai Aj Ao Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill73 {k t x y z Aa Ap Aq Ai Aj Ao Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z5 : k-Bc-Ba-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill74 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill75 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill76 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill77 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z2 : k+Ap+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill78 {k t x y z Ah Aa Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u55z6 : 2*k-Aq-Ao-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill79 {k t x y z Ah Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill80 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill81 {k t x y z Ah Ac Aa Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z0 : k+Bp > t+x+Bq)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill82 {k t x y z Ah Aq Aj Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u47z0 : Bo ≤ k-y-z)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill83 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u34z0 : y ≤ Bc)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t) : False := by
  omega

theorem kill84 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u34z0 : y ≤ Bc)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z5 : k-Bc-Ba-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill85 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u34z0 : y ≤ Bc)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u43z0 : 0 ≤ Bi)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill86 {k t x y z Ah Aq Aj Bh Bp Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill87 {k t x y z Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u7z0 : 2*y ≥ 2*t - k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj) : False := by
  omega

theorem kill88 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bp Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill89 {k t x y z Bh Bp Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u7z0 : 2*y ≥ 2*t - k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z0 : k+Bp > t+x+Bq) : False := by
  omega

theorem kill90 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z5 : k-Bp-Bo-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill91 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z3 : k+2*Bq > 2*t) : False := by
  omega

theorem kill92 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill93 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill94 {k t x y z Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill95 {k t x y z Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill96 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill97 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Ba Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill98 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z3 : k+2*Ah > 2*t) : False := by
  omega

theorem kill99 {k t x y z Bh Bq Bj : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z8 : (t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill100 {k t x y z Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill101 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Ba Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill102 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z4 : (6*t-5*k-(k-t+z-y+1)) < 0) : False := by
  omega

theorem kill103 {k t x y z Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill104 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill105 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill106 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z1 : Bq+(k-x-z) > t) : False := by
  omega

theorem kill107 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z4 : (6*t-5*k-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill108 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill109 {k t x y z Ah Ac Aa Bh Bp Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill110 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0) : False := by
  omega

theorem kill111 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z1 : Ah+(k-y-z) > t) : False := by
  omega

theorem kill112 {k t x y z Ah Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill113 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill114 {k t x y z Ah Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill115 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill116 {k t x y z Ah Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill117 {k t x y z Ah Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill118 {k t x y z Ah Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z5 : k-Bc-Ba-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill119 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t) : False := by
  omega

theorem kill120 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z5 : k-Bc-Ba-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill121 {k t x y z Ah Ac Aa Bh Ba Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill122 {k t x y z Ah Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill123 {k t x y z Ah Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill124 {k t x y z Ah Aa Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u37z0 : Ba ≤ k-y-z)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill125 {k t x y z Ah Aa Bh Ba Bq Bj : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill126 {k t x y z Ah Aa Bh Ba Bp Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill127 {k t x y z Ah Aa Bh Ba Bq Bj : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill128 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill129 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill130 {k t x y z Ah Ac Aa Bh Bc Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill131 {k t x y z Ah Ac Aa Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill132 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bc Ba Bq Bi Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u43z0 : 0 ≤ Bi)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u52z5 : k-Bc-Ba-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill133 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t) : False := by
  omega

theorem kill134 {k t x y z Ah Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill135 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill136 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u53z3 : k+2*Bq > 2*t) : False := by
  omega

theorem kill137 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z1 : Bq+(k-x-z) > t) : False := by
  omega

theorem kill138 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill139 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill140 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill141 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z5 : k-Bp-Bo-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill142 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z4 : (6*t-5*k-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill143 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill144 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z4 : (6*t-5*k-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill145 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill146 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z1 : Bq+(k-x-z) > t) : False := by
  omega

theorem kill147 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill148 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z5 : k-Bp-Bo-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill149 {k t x y z Ah Ac Aj : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u18z0 : 0 ≤ Aj)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill150 {k t x y z Ah Ac Aa Bh Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill151 {k t x y z Ah Ac Aa Bh Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill152 {k t x y z Ah Ac Aa Bh Bp Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill153 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill154 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bc Ba Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill155 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bc Ba Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill156 {k t x y z Ah Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill157 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z1 : Bq+(k-x-z) > t) : False := by
  omega

theorem kill158 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z5 : k-Bp-Bo-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill159 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill160 {k t x y z Ah Aa Bh Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill161 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill162 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill163 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bc Ba Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill164 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Bc Ba Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill165 {k t x y z Ah Ac Aa Bh Bc Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill166 {k t x y z Ah Ac Aa Aq Ai Aj Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u22z0 : 0 ≤ Ai)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill167 {k t x y z Ah Aa Ap Aq Ai Aj Ao : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u54z4 : (6*t-5*k-(k-t+z-y+1)) < 0) : False := by
  omega

theorem kill168 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill169 {k t x y z Ah Ac Aa Bh Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u4z0 : y ≥ z)
    (u5z0 : z ≥ 0)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill170 {k t x y z Ah Ac Aa Bh Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill171 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill172 {k t x y z Ah Ac Aa Aq Ai Aj Bh Bq Bj : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u22z0 : 0 ≤ Ai)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill173 {k t x y z Ah Aa Bh Bp Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z3 : k+2*Ah > 2*t) : False := by
  omega

theorem kill174 {k t x y z Ah Bh Bq Bj : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z3 : k+2*Ah > 2*t) : False := by
  omega

theorem kill175 {k t x y z Ah Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u5z0 : z ≥ 0)
    (u7z0 : 2*y ≥ 2*t - k)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u54z1 : Ah+(k-y-z) > t) : False := by
  omega

theorem kill176 {k t x y z Ah Ac Aa Bh Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill177 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill178 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill179 {k t x y z Ah Ac Aa Bh Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill180 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill181 {k t x y z Bh Bc Ba Bq Bi Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u43z0 : 0 ≤ Bi)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t) : False := by
  omega

theorem kill182 {k t x y z : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u53z4 : (6*t-5*k-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill183 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill184 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z8 : (t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill185 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill186 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill187 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill188 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill189 {k t x y z Ah Aa Bh Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill190 {k t x y z : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u54z8 : (t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) < 0) : False := by
  omega

theorem kill191 {k t x y z Ah Aa Bh Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill192 {k t x y z Ac Aa Ap Aq Ai Aj Ao : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u29z0 : 2*t < k+z+Ai+Aj+Ao)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill193 {k t x y z Ah Ac Aa Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill194 {k t x y z Ah Aa Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z5 : k-Bp-Bo-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill195 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u43z0 : 0 ≤ Bi)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill196 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u53z3 : k+2*Bq > 2*t) : False := by
  omega

theorem kill197 {k t x y z Ah Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill198 {k t x y z Ah Aa Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill199 {k t x y z Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u7z0 : 2*y ≥ 2*t - k)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u53z1 : Bq+(k-x-z) > t) : False := by
  omega

theorem kill200 {k t x y z Ah Ac Aa Bh Bp Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill201 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill202 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill203 {k t x y z Ah Ac Aa Bh Bc Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill204 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z5 : k-Bp-Bo-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill205 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill206 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill207 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill208 {k t x y z Aa Ap Aq Ai Aj Ao Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill209 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z5 : k-Bp-Bo-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill210 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill211 {k t x y z Ah Ac Aa Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill212 {k t x y z Ah Aa Bh Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill213 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0) : False := by
  omega

theorem kill214 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill215 {k t x y z Ah Ac Aa Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill216 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill217 {k t x y z Ah Ac Aa Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u14z0 : Ac ≤ k-y-z+(k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill218 {k t x y z Ah Ac Aa Bc : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill219 {k t x y z : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u7z0 : 2*y ≥ 2*t - k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u54z4 : (6*t-5*k-(k-t+z-y+1)) < 0) : False := by
  omega

theorem kill220 {k t x y z Ah Ac Aa Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill221 {k t x y z Ac Aa Aq Ai Aj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u7z0 : 2*y ≥ 2*t - k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u22z0 : 0 ≤ Ai)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill222 {k t x y z Ah Ac Aa Aq Ai Aj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u22z0 : 0 ≤ Ai)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u54z5 : k-Ac-Aa-(6*t-5*k-(k-t+z-y+1))+(k-y-z) > t) : False := by
  omega

theorem kill223 {k t x y z Ah Ac Aa Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill224 {k t x y z Ac Aa Ap Aq Ai Aj Ao : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill225 {k t x y Ah : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u7z0 : 2*y ≥ 2*t - k)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u54z3 : k+2*Ah > 2*t) : False := by
  omega

theorem kill226 {k t x y z Ah Aa Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z1 : Ah+(k-y-z) > t) : False := by
  omega

theorem kill227 {k t x y z Ah : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u7z0 : 2*y ≥ 2*t - k)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u54z1 : Ah+(k-y-z) > t) : False := by
  omega

theorem kill228 {k t x y z Ac Aa Aq Ai Aj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u13z0 : x ≤ Ac)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u22z0 : 0 ≤ Ai)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill229 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill230 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill231 {k t x y z Ah Aq Aj Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u43z0 : 0 ≤ Bi)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u53z5 : k-Bp-Bo-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill232 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill233 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill234 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill235 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z3 : k+2*Bq > 2*t) : False := by
  omega

theorem kill236 {k t x y z Ah Aq Aj Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill237 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill238 {k t x y z Bh Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u7z0 : 2*y ≥ 2*t - k)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u53z3 : k+2*Bq > 2*t) : False := by
  omega

theorem kill239 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u44z0 : Bi ≤ Bq)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill240 {k t x y z Ah Aq Aj Bh Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0) : False := by
  omega

theorem kill241 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u16z0 : Aa ≤ k-x-z)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill242 {k t x y z Ah Ac Aa Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill243 {k t x y z Ah Aq Aj Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u34z0 : y ≤ Bc)
    (u36z0 : Bh ≤ x+Bc-3*t+2*k-1)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill244 {k t x y z Ah Ac Aa Aq Ai Aj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u22z0 : 0 ≤ Ai)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u54z9 : k-Ac-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(k-y-z) > t) : False := by
  omega

theorem kill245 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u29z0 : 2*t < k+z+Ai+Aj+Ao)
    (u54z11 : 3*k-2*Ac-2*Aa-2*(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill246 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u29z0 : 2*t < k+z+Ai+Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u37z0 : Ba ≤ k-y-z)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill247 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u29z0 : 2*t < k+z+Ai+Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z10 : 2*k-Bh-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill248 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u29z0 : 2*t < k+z+Ai+Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u37z0 : Ba ≤ k-y-z)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill249 {k t x y z Ah Aq Aj Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill250 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bp Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u29z0 : 2*t < k+z+Ai+Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill251 {k t x y z Ah Aa Aq Aj Bh Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z6 : 2*k-Bh-Ba-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill252 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u29z0 : 2*t < k+z+Ai+Aj+Ao)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u51z1 : 2*t < k+y+Bq+Bj)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill253 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u29z0 : 2*t < k+z+Ai+Aj+Ao)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill254 {k t x y z Ah Aq Aj Bh Bp Bq Bi Bj Bo : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u40z1 : Bj ≤ x+z+Bh-t)
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u50z0 : 2*t < k+z+Bi+Bj+Bo)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill255 {k t x y z Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u7z0 : 2*y ≥ 2*t - k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z5 : k-Bp-Bo-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill256 {k t x y z Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u53z1 : Bq+(k-x-z) > t) : False := by
  omega

theorem kill257 {k t x y z Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z7 : 3*k-2*Bp-2*Bo-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill258 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z0 : k+Bc > t+x+Bh)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill259 {k t x y z Ah Ac Aa Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill260 {k t x y z Ah Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u7z0 : 2*y ≥ 2*t - k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z0 : k+Bc > t+x+Bh)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill261 {k t x y z Ah Ac Aa Bh Bc Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z0 : k+Bc > t+x+Bh)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill262 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u13z0 : x ≤ Ac)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill263 {k t x y z Aa Ap Aq Ai Aj Ao Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u4z0 : y ≥ z)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u16z0 : Aa ≤ k-x-z)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u27z0 : 2*t < x+y+Aa+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill264 {k t x y z Ah Ac Aa Bp Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z0 : k+Ac > t+y+Ah) : False := by
  omega

theorem kill265 {k t x y z Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u44z0 : Bi ≤ Bq)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z9 : k-Bp-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(k-x-z) > t) : False := by
  omega

theorem kill266 {k t x y z Bq Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u53z3 : k+2*Bq > 2*t) : False := by
  omega

theorem kill267 {k t x y z Ah Aa Bh Bc Ba Bp Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u52z0 : k+Bc > t+x+Bh)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill268 {k t x y z Ah Aa Bh Bc Ba Bp Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u52z0 : k+Bc > t+x+Bh)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill269 {k t x y z Ah Ac Aa Aq Aj Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill270 {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u26z0 : Ao ≤ k-x-z)
    (u28z0 : 2*t < x+y+Ao+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z10 : 2*k-Bq-Bo-(t-x-(k-y-z)-(k-t+z-x+1)-Bj)+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill271 {k t x y z Ah Aq Aj Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill272 {k t x y z Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u45z0 : Bq ≤ 3*k-3*t-z+Bj-1)
    (u49z0 : 2*t < y+x+Bo+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z11 : 3*k-2*Bp-2*Bo-2*(t-x-(k-y-z)-(k-t+z-x+1)-Bj) > 2*t) : False := by
  omega

theorem kill273 {k t x y z Ap Aq Ai Aj Ao Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u26z0 : Ao ≤ k-x-z)
    (u28z0 : 2*t < x+y+Ao+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0) : False := by
  omega

theorem kill274 {k t x y z Ah Aq Aj Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0) : False := by
  omega

theorem kill275 {k t x y z Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u53z8 : (t-x-(k-y-z)-(k-t+z-x+1)-Bj) < 0) : False := by
  omega

theorem kill276 {k t x y z Ah Ac Aa Bh Bc Ba Bp Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u52z0 : k+Bc > t+x+Bh)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z2 : k+Ac+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill277 {k t x y z Ah Ac Aa Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u13z0 : x ≤ Ac)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill278 {k t x y z Ah Aa Bh Bc Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z10 : 2*k-Ah-Aa-(t-y-(k-x-z)-(k-t+z-y+1)-(k-t+z-x+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill279 {k t x y z Ah Ac Aa Aq Aj Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u13z0 : x ≤ Ac)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t) : False := by
  omega

theorem kill280 {k t x y z Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u7z0 : 2*y ≥ 2*t - k)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z5 : k-Bc-Ba-(6*t-5*k-(k-t+z-x+1))+(k-x-z) > t) : False := by
  omega

theorem kill281 {k t x y z Ah Ap Aq Ai Aj Ao Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u4z0 : y ≥ z)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u26z0 : Ao ≤ k-x-z)
    (u28z0 : 2*t < x+y+Ao+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t) : False := by
  omega

theorem kill282 {k t x y z Ah Ac Aa Aq Aj Bh Bc Ba : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u33z0 : Bh ≤ 4*(k-t)-y)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u37z0 : Ba ≤ k-y-z)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill283 {k t x y z Ah Ac Aa Bh Bc Ba : Int}
    (u0z0 : k ≥ 3)
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u35z0 : Bc ≤ k-x-z+(k-t+z-y+1))
    (u38z0 : Ba+Bh+Bc ≤ k)
    (u52z2 : k+Bc+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z6 : 2*k-Ah-Aa-(6*t-5*k-(k-t+z-y+1))+(x+Ba+2*(k-t+z-y+1)+Bh+3*k-y-4*t) > 2*t) : False := by
  omega

theorem kill284 {k t x y z Ap Aq Ai Aj Ao Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u19z0 : Aj ≤ (k-t+z-x+1))
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u26z0 : Ao ≤ k-x-z)
    (u28z0 : 2*t < x+y+Ao+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill285 {k t x y z Ah Aq Aj Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z9 : k-Bc-Ba-(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1))+(k-x-z) > t) : False := by
  omega

theorem kill286 {k t x y z Ah Aq Aj Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill287 {k t x y z Ah Aq Aj Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill288 {k t x y z Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u10z0 : 1 ≤ (k-t+z-x+1))
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z7 : 3*k-2*Bc-2*Ba-2*(6*t-5*k-(k-t+z-x+1)) > 2*t) : False := by
  omega

theorem kill289 {k t x y z Ah Ap Aq Ai Aj Ao Bc Ba Bp Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u12z0 : Ah ≤ 4*(k-t)-x)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u20z0 : x ≤ Ap)
    (u25z0 : Aq+Ap+Ao ≤ k)
    (u26z0 : Ao ≤ k-x-z)
    (u28z0 : 2*t < x+y+Ao+(k-y-z)+2*(k-t+z-x+1)+Aj+Aq-Ai)
    (u30z0 : 3*t < 2*k+Ai+2*Aj+Ao)
    (u34z0 : y ≤ Bc)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u41z0 : y ≤ Bp)
    (u46z0 : Bq+Bp+Bo ≤ k)
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u52z11 : 3*k-2*Bc-2*Ba-2*(t-x-(k-y-z)-(k-t+z-x+1)-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill290 {k t x y z Ah Ac Aa Aq Aj Bp Bj : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u3z0 : x ≥ y)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u16z0 : Aa ≤ k-x-z)
    (u17z0 : Aa+Ah+Ac ≤ k)
    (u19z1 : Aj ≤ y+z+Ah-t)
    (u24z0 : Aq ≤ 3*k-3*t-z+Aj-1)
    (u30z1 : 2*t < k+x+Aq+Aj)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u42z0 : Bp ≤ k-x-z+Bj)
    (u53z2 : k+Bp+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

theorem kill291 {k t x y z Ah Ac Aa Ba Bq Bi Bj Bo : Int}
    (u1z0 : 44*t ≥ 37*k)
    (u2z0 : 19*t ≤ 16*k - 1)
    (u3z0 : x ≥ y)
    (u6z0 : 2*x + y ≤ 2*k - t + 1)
    (u8z0 : z ≤ x + y + 2*k - 3*t - 1)
    (u15z0 : Ah ≤ y+Ac-3*t+2*k-1)
    (u37z0 : Ba ≤ k-y-z)
    (u40z0 : Bj ≤ (k-t+z-y+1))
    (u48z0 : 2*t < y+x+Ba+(k-x-z)+2*(k-t+z-y+1)+Bj+Bq-Bi)
    (u51z0 : 3*t < 2*k+Bi+2*Bj+Bo)
    (u53z6 : 2*k-Bq-Bo-(6*t-5*k-(k-t+z-x+1))+(y+Aa+2*(k-t+z-x+1)+Ah+3*k-x-4*t) > 2*t)
    (u54z7 : 3*k-2*Ac-2*Aa-2*(6*t-5*k-(k-t+z-y+1)) > 2*t) : False := by
  omega

set_option maxHeartbeats 20000000
theorem impossible {k t x y z Ah Ac Aa Ap Aq Ai Aj Ao Bh Bc Ba Bp Bq Bi Bj Bo : Int}
    (a : Initial k t x y z)
    (l : Response k t x y z Ah Ac Aa Ap Aq Ai Aj Ao)
    (r : Response k t y x z Bh Bc Ba Bp Bq Bi Bj Bo)
    (u52 : Blocked k t x y z Ah Aa Bh Bc Ba (k-t+z-y+1))
    (u53 : Blocked k t x y z Ah Aa Bq Bp Bo Bj)
    (u54 : Blocked k t y x z Bh Ba Ah Ac Aa (k-t+z-x+1))
    (u55 : Blocked k t y x z Bh Ba Aq Ap Ao Aj) : False := by
  unfold Initial at a
  unfold Response at l r
  unfold Blocked at u52 u53 u54 u55
  dsimp only at l r u52 u53 u54 u55
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩ := a
  obtain ⟨u10,u11,u12,u13,u14,u15,u16,u17,u18,u19,u20,u21,u22,u23,u24,u25,u26,u27,u28,u29,u30⟩ := l
  obtain ⟨u31,u32,u33,u34,u35,u36,u37,u38,u39,u40,u41,u42,u43,u44,u45,u46,u47,u48,u49,u50,u51⟩ := r
  rcases u40 with u40 | u40
  · rcases u51 with u51 | u51
    · rcases u19 with u19 | u19
      · rcases u30 with u30 | u30
        · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
          · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · rcases u55 with u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55
                · exact kill0 u1 u8 u10 u16 u19 u25 u26 u27 u30 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill48 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill46 u1 u3 u8 u10 u16 u19 u25 u27 u30 u35 u37 u52 u55
                · exact kill54 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill49 u1 u6 u8 u10 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill51 u1 u8 u10 u19 u20 u22 u24 u28 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill53 u1 u8 u10 u16 u19 u27 u30 u35 u37 u40 u42 u46 u47 u48 u51 u52 u53 u55
                · exact kill52 u1 u8 u16 u19 u20 u23 u24 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill50 u1 u3 u8 u10 u19 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill56 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill47 u1 u8 u10 u16 u19 u27 u30 u33 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill55 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill81 u1 u8 u10 u16 u17 u35 u37 u40 u46 u47 u48 u51 u52 u53 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill73 u1 u2 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
              · rcases u55 with u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55
                · exact kill0 u1 u8 u10 u16 u19 u25 u26 u27 u30 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill48 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill60 u1 u8 u10 u14 u16 u19 u21 u37 u40 u42 u46 u47 u48 u51 u52 u53 u54 u55
                · exact kill54 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill49 u1 u6 u8 u10 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill51 u1 u8 u10 u19 u20 u22 u24 u28 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill61 u1 u8 u10 u14 u16 u19 u27 u30 u37 u40 u42 u46 u47 u48 u51 u52 u53 u54 u55
                · exact kill52 u1 u8 u16 u19 u20 u23 u24 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill50 u1 u3 u8 u10 u19 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill56 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill47 u1 u8 u10 u16 u19 u27 u30 u33 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill55 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
              · exact kill72 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill71 u1 u2 u8 u10 u16 u19 u20 u25 u27 u30 u34 u40 u45 u47 u48 u51 u52
              · rcases u55 with u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55
                · exact kill0 u1 u8 u10 u16 u19 u25 u26 u27 u30 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill48 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill77 u1 u3 u8 u10 u12 u16 u19 u25 u27 u30 u37 u40 u42 u47 u48 u51 u52 u53 u55
                · exact kill54 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill49 u1 u6 u8 u10 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill51 u1 u8 u10 u19 u20 u22 u24 u28 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill78 u1 u8 u10 u12 u16 u19 u27 u30 u37 u40 u42 u46 u47 u48 u51 u52 u53 u55
                · exact kill52 u1 u8 u16 u19 u20 u23 u24 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill50 u1 u3 u8 u10 u19 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill56 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill47 u1 u8 u10 u16 u19 u27 u30 u33 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill55 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
              · exact kill70 u1 u6 u8 u10 u34 u37 u40 u42 u47 u48 u51 u52 u53
            · exact kill69 u1 u8 u10 u12 u37 u40 u42 u46 u47 u48 u51 u53 u54
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · rcases u55 with u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55
                · exact kill0 u1 u8 u10 u16 u19 u25 u26 u27 u30 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill48 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill46 u1 u3 u8 u10 u16 u19 u25 u27 u30 u35 u37 u52 u55
                · exact kill54 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill49 u1 u6 u8 u10 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill51 u1 u8 u10 u19 u20 u22 u24 u28 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill53 u1 u8 u10 u16 u19 u27 u30 u35 u37 u40 u42 u46 u47 u48 u51 u52 u53 u55
                · exact kill52 u1 u8 u16 u19 u20 u23 u24 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill50 u1 u3 u8 u10 u19 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill56 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill47 u1 u8 u10 u16 u19 u27 u30 u33 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill55 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill73 u1 u2 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill58 u1 u8 u10 u17 u19 u20 u25 u26 u28 u30 u37 u40 u42 u47 u48 u51 u52 u53 u54
              · exact kill72 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill71 u1 u2 u8 u10 u16 u19 u20 u25 u27 u30 u34 u40 u45 u47 u48 u51 u52
              · exact kill75 u1 u8 u10 u16 u17 u19 u20 u25 u27 u30 u37 u40 u42 u47 u48 u51 u52 u53 u54
              · exact kill70 u1 u6 u8 u10 u34 u37 u40 u42 u47 u48 u51 u52 u53
            · exact kill63 u1 u8 u10 u12 u37 u40 u42 u46 u47 u48 u51 u53 u54
            · exact kill66 u1 u6 u8 u10 u37 u40 u42 u47 u48 u51 u53 u54
            · exact kill65 u1 u8 u10 u13 u19 u20 u25 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53 u54
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · rcases u55 with u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55
                · exact kill0 u1 u8 u10 u16 u19 u25 u26 u27 u30 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill48 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill46 u1 u3 u8 u10 u16 u19 u25 u27 u30 u35 u37 u52 u55
                · exact kill54 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill49 u1 u6 u8 u10 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill51 u1 u8 u10 u19 u20 u22 u24 u28 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill53 u1 u8 u10 u16 u19 u27 u30 u35 u37 u40 u42 u46 u47 u48 u51 u52 u53 u55
                · exact kill52 u1 u8 u16 u19 u20 u23 u24 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill50 u1 u3 u8 u10 u19 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill56 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill47 u1 u8 u10 u16 u19 u27 u30 u33 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill55 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill80 u1 u8 u10 u13 u17 u35 u37 u38 u40 u46 u47 u48 u51 u52 u53 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill73 u1 u2 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill67 u1 u8 u10 u16 u19 u20 u25 u27 u30 u37 u40 u42 u47 u48 u51 u52 u53 u54
              · exact kill72 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill71 u1 u2 u8 u10 u16 u19 u20 u25 u27 u30 u34 u40 u45 u47 u48 u51 u52
              · exact kill76 u1 u8 u10 u16 u19 u20 u25 u27 u30 u37 u40 u42 u47 u48 u51 u52 u53 u54
              · exact kill70 u1 u6 u8 u10 u34 u37 u40 u42 u47 u48 u51 u52 u53
            · exact kill59 u1 u3 u8 u10 u13 u19 u20 u25 u27 u30 u37 u40 u42 u47 u48 u51 u53 u54
            · exact kill68 u1 u3 u8 u10 u37 u40 u42 u47 u48 u51 u53 u54
            · exact kill62 u1 u8 u10 u13 u19 u20 u25 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53 u54
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · rcases u55 with u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55 | u55
                · exact kill0 u1 u8 u10 u16 u19 u25 u26 u27 u30 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill48 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill46 u1 u3 u8 u10 u16 u19 u25 u27 u30 u35 u37 u52 u55
                · exact kill54 u1 u8 u10 u19 u24 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill49 u1 u6 u8 u10 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill51 u1 u8 u10 u19 u20 u22 u24 u28 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill53 u1 u8 u10 u16 u19 u27 u30 u35 u37 u40 u42 u46 u47 u48 u51 u52 u53 u55
                · exact kill52 u1 u8 u16 u19 u20 u23 u24 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill50 u1 u3 u8 u10 u19 u37 u40 u42 u47 u48 u51 u53 u55
                · exact kill56 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
                · exact kill47 u1 u8 u10 u16 u19 u27 u30 u33 u37 u40 u46 u47 u48 u51 u53 u55
                · exact kill55 u1 u8 u10 u19 u20 u25 u28 u30 u37 u40 u42 u46 u47 u48 u51 u53 u55
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill79 u1 u8 u10 u33 u35 u37 u40 u46 u47 u48 u51 u52 u53 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill73 u1 u2 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill57 u1 u6 u8 u10 u37 u40 u42 u47 u48 u51 u52 u53 u54
              · exact kill72 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill71 u1 u2 u8 u10 u16 u19 u20 u25 u27 u30 u34 u40 u45 u47 u48 u51 u52
              · exact kill74 u1 u8 u10 u16 u19 u20 u25 u27 u30 u37 u40 u42 u47 u48 u51 u52 u53 u54
              · exact kill70 u1 u6 u8 u10 u34 u37 u40 u42 u47 u48 u51 u52 u53
            · exact kill64 u1 u8 u10 u13 u19 u20 u25 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53 u54
          · exact kill256 u1 u2 u3 u8 u10 u40 u45 u53
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill264 u1 u3 u8 u10 u16 u17 u40 u42 u53 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill276 u1 u3 u8 u10 u17 u35 u37 u40 u42 u52 u53 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill267 u1 u2 u3 u8 u10 u35 u37 u40 u42 u52 u53 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill268 u1 u2 u3 u8 u10 u35 u37 u40 u42 u52 u53 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill218 u1 u3 u8 u10 u16 u17 u35 u52 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill283 u0 u1 u3 u8 u15 u16 u17 u35 u38 u52 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill278 u1 u3 u8 u10 u33 u35 u37 u52 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill73 u1 u2 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill264 u1 u3 u8 u10 u16 u17 u40 u42 u53 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill72 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill71 u1 u2 u8 u10 u16 u19 u20 u25 u27 u30 u34 u40 u45 u47 u48 u51 u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill264 u1 u3 u8 u10 u16 u17 u40 u42 u53 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill212 u1 u2 u6 u8 u10 u52 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill160 u1 u2 u3 u6 u8 u52 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill277 u1 u2 u6 u8 u10 u13 u17 u34 u40 u46 u48 u51 u52 u53
          · exact kill266 u1 u2 u8 u10 u40 u45 u53
          · exact kill182 u1 u2 u3 u6 u8 u53
          · exact kill255 u1 u2 u7 u8 u40 u41 u45 u49 u51 u53
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill259 u1 u2 u3 u6 u8 u16 u17 u37 u40 u48 u51 u53 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill261 u1 u2 u8 u12 u16 u17 u35 u37 u40 u48 u51 u52 u53 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill258 u1 u2 u6 u8 u15 u16 u17 u35 u37 u40 u48 u51 u52 u53 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill260 u1 u2 u6 u7 u8 u35 u37 u40 u48 u51 u52 u53 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill218 u1 u3 u8 u10 u16 u17 u35 u52 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill283 u0 u1 u3 u8 u15 u16 u17 u35 u38 u52 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill278 u1 u3 u8 u10 u33 u35 u37 u52 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill73 u1 u2 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill259 u1 u2 u3 u6 u8 u16 u17 u37 u40 u48 u51 u53 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill72 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u34 u40 u41 u46 u48 u51 u52
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill71 u1 u2 u8 u10 u16 u19 u20 u25 u27 u30 u34 u40 u45 u47 u48 u51 u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill259 u1 u2 u3 u6 u8 u16 u17 u37 u40 u48 u51 u53 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill212 u1 u2 u6 u8 u10 u52 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill160 u1 u2 u3 u6 u8 u52 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill284 u1 u6 u8 u10 u19 u20 u25 u26 u28 u30 u34 u40 u41 u46 u48 u51 u52
          · exact kill257 u1 u2 u6 u8 u10 u40 u41 u45 u49 u51 u53
          · exact kill273 u1 u2 u8 u19 u20 u25 u26 u28 u30 u40 u53
          · exact kill265 u1 u2 u6 u8 u10 u40 u41 u44 u45 u51 u53
          · exact kill262 u1 u2 u8 u12 u13 u16 u17 u19 u20 u25 u27 u30 u37 u40 u48 u51 u53
          · exact kill263 u1 u2 u4 u8 u16 u19 u20 u25 u27 u30 u40 u41 u45 u49 u51 u53
        · exact kill41 u0 u1 u3 u6 u8 u19 u24 u30
      · rcases u30 with u30 | u30
        · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
          · exact kill149 u0 u1 u8 u14 u18 u19 u54
          · exact kill227 u1 u2 u3 u7 u10 u12 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill1 u1 u8 u12 u15 u16 u17 u19 u20 u25 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53
              · exact kill256 u1 u2 u3 u8 u10 u40 u45 u53
              · exact kill276 u1 u3 u8 u10 u17 u35 u37 u40 u42 u52 u53 u54
              · exact kill266 u1 u2 u8 u10 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill255 u1 u2 u7 u8 u40 u41 u45 u49 u51 u53
              · exact kill261 u1 u2 u8 u12 u16 u17 u35 u37 u40 u48 u51 u52 u53 u54
              · exact kill257 u1 u2 u6 u8 u10 u40 u41 u45 u49 u51 u53
              · exact kill275 u1 u2 u6 u8 u10 u40 u53
              · exact kill265 u1 u2 u6 u8 u10 u40 u41 u44 u45 u51 u53
              · exact kill270 u1 u2 u6 u8 u13 u15 u17 u19 u20 u25 u26 u28 u30 u37 u40 u48 u51 u53
              · exact kill272 u1 u2 u6 u8 u10 u40 u41 u45 u49 u51 u53
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill280 u1 u2 u6 u7 u8 u34 u40 u41 u46 u48 u51 u52
            · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
            · exact kill288 u1 u2 u6 u8 u10 u34 u40 u41 u46 u48 u51 u52
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill281 u1 u2 u4 u8 u12 u19 u20 u25 u26 u28 u30 u34 u40 u41 u46 u48 u51 u52
            · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
            · exact kill289 u1 u2 u6 u8 u12 u19 u20 u25 u26 u28 u30 u34 u40 u41 u46 u48 u51 u52
          · exact kill225 u1 u2 u3 u7 u12 u54
          · exact kill167 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u54
          · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill1 u1 u8 u12 u15 u16 u17 u19 u20 u25 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53
              · exact kill256 u1 u2 u3 u8 u10 u40 u45 u53
              · exact kill267 u1 u2 u3 u8 u10 u35 u37 u40 u42 u52 u53 u54
              · exact kill266 u1 u2 u8 u10 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill255 u1 u2 u7 u8 u40 u41 u45 u49 u51 u53
              · exact kill258 u1 u2 u6 u8 u15 u16 u17 u35 u37 u40 u48 u51 u52 u53 u54
              · exact kill257 u1 u2 u6 u8 u10 u40 u41 u45 u49 u51 u53
              · exact kill275 u1 u2 u6 u8 u10 u40 u53
              · exact kill265 u1 u2 u6 u8 u10 u40 u41 u44 u45 u51 u53
              · exact kill270 u1 u2 u6 u8 u13 u15 u17 u19 u20 u25 u26 u28 u30 u37 u40 u48 u51 u53
              · exact kill272 u1 u2 u6 u8 u10 u40 u41 u45 u49 u51 u53
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill283 u0 u1 u3 u8 u15 u16 u17 u35 u38 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill280 u1 u2 u6 u7 u8 u34 u40 u41 u46 u48 u51 u52
            · exact kill189 u1 u2 u3 u6 u8 u52 u54
            · exact kill288 u1 u2 u6 u8 u10 u34 u40 u41 u46 u48 u51 u52
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill281 u1 u2 u4 u8 u12 u19 u20 u25 u26 u28 u30 u34 u40 u41 u46 u48 u51 u52
            · exact kill162 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u52 u54
            · exact kill289 u1 u2 u6 u8 u12 u19 u20 u25 u26 u28 u30 u34 u40 u41 u46 u48 u51 u52
          · exact kill216 u1 u2 u3 u6 u8 u12 u15 u19 u20 u25 u27 u30 u54
          · exact kill190 u1 u2 u3 u8 u54
          · exact kill230 u1 u2 u3 u6 u8 u12 u15 u19 u20 u25 u27 u30 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill1 u1 u8 u12 u15 u16 u17 u19 u20 u25 u27 u30 u37 u40 u42 u46 u47 u48 u51 u53
              · exact kill256 u1 u2 u3 u8 u10 u40 u45 u53
              · exact kill268 u1 u2 u3 u8 u10 u35 u37 u40 u42 u52 u53 u54
              · exact kill266 u1 u2 u8 u10 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill255 u1 u2 u7 u8 u40 u41 u45 u49 u51 u53
              · exact kill260 u1 u2 u6 u7 u8 u35 u37 u40 u48 u51 u52 u53 u54
              · exact kill257 u1 u2 u6 u8 u10 u40 u41 u45 u49 u51 u53
              · exact kill275 u1 u2 u6 u8 u10 u40 u53
              · exact kill265 u1 u2 u6 u8 u10 u40 u41 u44 u45 u51 u53
              · exact kill270 u1 u2 u6 u8 u13 u15 u17 u19 u20 u25 u26 u28 u30 u37 u40 u48 u51 u53
              · exact kill272 u1 u2 u6 u8 u10 u40 u41 u45 u49 u51 u53
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill278 u1 u3 u8 u10 u33 u35 u37 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill280 u1 u2 u6 u7 u8 u34 u40 u41 u46 u48 u51 u52
            · exact kill191 u1 u2 u3 u6 u8 u52 u54
            · exact kill288 u1 u2 u6 u8 u10 u34 u40 u41 u46 u48 u51 u52
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill281 u1 u2 u4 u8 u12 u19 u20 u25 u26 u28 u30 u34 u40 u41 u46 u48 u51 u52
            · exact kill160 u1 u2 u3 u6 u8 u52 u54
            · exact kill289 u1 u2 u6 u8 u12 u19 u20 u25 u26 u28 u30 u34 u40 u41 u46 u48 u51 u52
          · exact kill229 u1 u2 u3 u6 u8 u12 u15 u19 u20 u25 u27 u30 u54
        · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
          · exact kill2 u1 u3 u6 u8 u12 u19 u24 u30 u37 u40 u42 u47 u48 u51 u53
          · exact kill256 u1 u2 u3 u8 u10 u40 u45 u53
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill149 u0 u1 u8 u14 u18 u19 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill276 u1 u3 u8 u10 u17 u35 u37 u40 u42 u52 u53 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill267 u1 u2 u3 u8 u10 u35 u37 u40 u42 u52 u53 u54
              · exact kill290 u1 u3 u8 u15 u16 u17 u19 u24 u30 u40 u42 u53 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill268 u1 u2 u3 u8 u10 u35 u37 u40 u42 u52 u53 u54
              · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill149 u0 u1 u8 u14 u18 u19 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill282 u1 u3 u8 u15 u16 u17 u19 u24 u30 u33 u35 u37 u52 u54
              · exact kill290 u1 u3 u8 u15 u16 u17 u19 u24 u30 u40 u42 u53 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill278 u1 u3 u8 u10 u33 u35 u37 u52 u54
              · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill280 u1 u2 u6 u7 u8 u34 u40 u41 u46 u48 u51 u52
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill149 u0 u1 u8 u14 u18 u19 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill290 u1 u3 u8 u15 u16 u17 u19 u24 u30 u40 u42 u53 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
            · exact kill287 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill279 u1 u3 u8 u13 u15 u17 u19 u24 u30 u34 u40 u42 u46 u48 u51 u52 u53
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill149 u0 u1 u8 u14 u18 u19 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill212 u1 u2 u6 u8 u10 u52 u54
              · exact kill290 u1 u3 u8 u15 u16 u17 u19 u24 u30 u40 u42 u53 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill160 u1 u2 u3 u6 u8 u52 u54
              · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
            · exact kill277 u1 u2 u6 u8 u10 u13 u17 u34 u40 u46 u48 u51 u52 u53
          · exact kill266 u1 u2 u8 u10 u40 u45 u53
          · exact kill182 u1 u2 u3 u6 u8 u53
          · exact kill255 u1 u2 u7 u8 u40 u41 u45 u49 u51 u53
          · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
            · exact kill149 u0 u1 u8 u14 u18 u19 u54
            · exact kill227 u1 u2 u3 u7 u10 u12 u54
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill261 u1 u2 u8 u12 u16 u17 u35 u37 u40 u48 u51 u52 u53 u54
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill280 u1 u2 u6 u7 u8 u34 u40 u41 u46 u48 u51 u52
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill287 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill285 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
              · exact kill286 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
            · exact kill225 u1 u2 u3 u7 u12 u54
            · exact kill219 u1 u6 u7 u8 u54
            · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill258 u1 u2 u6 u8 u15 u16 u17 u35 u37 u40 u48 u51 u52 u53 u54
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill282 u1 u3 u8 u15 u16 u17 u19 u24 u30 u33 u35 u37 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill280 u1 u2 u6 u7 u8 u34 u40 u41 u46 u48 u51 u52
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill287 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill285 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill212 u1 u2 u6 u8 u10 u52 u54
              · exact kill286 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
            · exact kill291 u1 u2 u3 u6 u8 u15 u37 u40 u48 u51 u53 u54
            · exact kill190 u1 u2 u3 u8 u54
            · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill260 u1 u2 u6 u7 u8 u35 u37 u40 u48 u51 u52 u53 u54
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill278 u1 u3 u8 u10 u33 u35 u37 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill280 u1 u2 u6 u7 u8 u34 u40 u41 u46 u48 u51 u52
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill287 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill285 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
              · exact kill160 u1 u2 u3 u6 u8 u52 u54
              · exact kill286 u1 u3 u6 u8 u12 u19 u24 u30 u34 u40 u41 u46 u48 u51 u52
            · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
          · exact kill257 u1 u2 u6 u8 u10 u40 u41 u45 u49 u51 u53
          · exact kill274 u1 u3 u6 u8 u12 u19 u24 u30 u40 u53
          · exact kill265 u1 u2 u6 u8 u10 u40 u41 u44 u45 u51 u53
          · exact kill269 u1 u3 u6 u8 u12 u15 u17 u19 u24 u30 u37 u40 u48 u51 u53
          · exact kill271 u1 u3 u6 u8 u12 u19 u24 u30 u40 u41 u45 u49 u51 u53
    · exact kill87 u1 u6 u7 u8 u40 u45 u51
  · rcases u19 with u19 | u19
    · rcases u30 with u30 | u30
      · rcases u51 with u51 | u51
        · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
          · exact kill3 u0 u1 u8 u35 u39 u40 u52
          · exact kill5 u1 u2 u3 u7 u10 u33 u52
          · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
            · exact kill218 u1 u3 u8 u10 u16 u17 u35 u52 u54
            · exact kill227 u1 u2 u3 u7 u10 u12 u54
            · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
            · exact kill225 u1 u2 u3 u7 u12 u54
            · exact kill219 u1 u6 u7 u8 u54
            · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
            · exact kill283 u0 u1 u3 u8 u15 u16 u17 u35 u38 u52 u54
            · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
            · exact kill190 u1 u2 u3 u8 u54
            · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
            · exact kill278 u1 u3 u8 u10 u33 u35 u37 u52 u54
            · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
          · exact kill17 u1 u2 u7 u33 u52
          · exact kill9 u1 u2 u3 u6 u8 u52
          · exact kill43 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u51 u52
          · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
            · exact kill6 u1 u3 u6 u8 u13 u17 u33 u40 u42 u47 u48 u51 u52 u53
            · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill200 u1 u3 u8 u10 u16 u17 u33 u40 u42 u53 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill196 u1 u2 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u53
            · exact kill182 u1 u2 u3 u6 u8 u53
            · exact kill194 u1 u2 u3 u6 u8 u12 u16 u33 u40 u41 u45 u48 u51 u52 u53
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill193 u1 u2 u3 u6 u8 u14 u16 u33 u40 u48 u51 u52 u53 u54
              · exact kill226 u1 u2 u3 u8 u12 u16 u33 u40 u48 u51 u52 u53 u54
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill220 u1 u2 u3 u6 u8 u12 u13 u33 u40 u48 u51 u52 u53 u54
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
            · exact kill198 u1 u2 u3 u6 u8 u12 u16 u33 u40 u41 u45 u48 u51 u52 u53
            · exact kill110 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u53
            · exact kill195 u1 u6 u8 u10 u16 u19 u20 u25 u27 u30 u33 u40 u41 u43 u45 u49 u53
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill131 u1 u3 u6 u8 u14 u16 u33 u40 u41 u46 u48 u50 u52 u53 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill223 u1 u2 u3 u6 u8 u15 u33 u40 u48 u51 u52 u53 u54
            · exact kill197 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u48 u51 u52 u53
          · exact kill42 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u47 u48 u51 u52
          · exact kill18 u0 u1 u6 u8 u10 u52
          · exact kill119 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52
          · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill45 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u38 u40 u42 u47 u48 u51 u52 u53
              · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
              · exact kill200 u1 u3 u8 u10 u16 u17 u33 u40 u42 u53 u54
              · exact kill196 u1 u2 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill209 u1 u2 u6 u8 u13 u16 u17 u19 u20 u25 u27 u30 u33 u40 u41 u45 u48 u51 u52 u53
              · exact kill217 u1 u3 u6 u8 u12 u14 u16 u33 u40 u48 u51 u52 u53 u54
              · exact kill210 u1 u2 u6 u8 u13 u16 u17 u19 u20 u25 u27 u30 u33 u40 u41 u45 u48 u51 u52 u53
              · exact kill110 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u53
              · exact kill195 u1 u6 u8 u10 u16 u19 u20 u25 u27 u30 u33 u40 u41 u43 u45 u49 u53
              · exact kill104 u1 u6 u8 u14 u16 u19 u20 u25 u27 u30 u33 u40 u41 u46 u48 u50 u52 u53 u54
              · exact kill208 u1 u6 u8 u10 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u53
            · exact kill227 u1 u2 u3 u7 u10 u12 u54
            · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
            · exact kill225 u1 u2 u3 u7 u12 u54
            · exact kill219 u1 u6 u7 u8 u54
            · exact kill221 u1 u2 u3 u7 u8 u13 u19 u22 u24 u27 u54
            · exact kill212 u1 u2 u6 u8 u10 u52 u54
            · exact kill192 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u29 u54
            · exact kill190 u1 u2 u3 u8 u54
            · exact kill228 u1 u2 u3 u8 u10 u13 u19 u22 u24 u27 u54
            · exact kill160 u1 u2 u3 u6 u8 u52 u54
            · exact kill224 u1 u2 u3 u6 u8 u13 u19 u20 u25 u27 u30 u54
          · exact kill44 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u51 u52
        · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
          · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
            · exact kill89 u1 u2 u6 u7 u8 u33 u40 u42 u51 u53
            · exact kill106 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · exact kill109 u1 u8 u10 u12 u14 u16 u33 u40 u42 u45 u51 u53 u54
            · exact kill91 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · exact kill107 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · exact kill90 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u51 u53
            · exact kill105 u1 u6 u8 u14 u16 u19 u20 u25 u27 u30 u33 u40 u45 u49 u50 u51 u53 u54
            · exact kill92 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
            · exact kill110 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u53
            · exact kill108 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill3 u0 u1 u8 u35 u39 u40 u52
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill130 u1 u3 u8 u13 u16 u17 u33 u35 u40 u45 u51 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill120 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u51 u52
              · exact kill131 u1 u3 u6 u8 u14 u16 u33 u40 u41 u46 u48 u50 u52 u53 u54
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill119 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52
              · exact kill104 u1 u6 u8 u14 u16 u19 u20 u25 u27 u30 u33 u40 u41 u46 u48 u50 u52 u53 u54
              · exact kill113 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52 u53
            · exact kill93 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
          · exact kill111 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u54
          · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
            · exact kill89 u1 u2 u6 u7 u8 u33 u40 u42 u51 u53
            · exact kill106 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill3 u0 u1 u8 u35 u39 u40 u52
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill118 u0 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53
              · exact kill121 u1 u3 u6 u8 u12 u14 u16 u33 u40 u45 u51 u52 u54
              · exact kill115 u1 u3 u6 u8 u12 u14 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill119 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52
              · exact kill96 u1 u6 u8 u16 u17 u19 u20 u25 u27 u30 u33 u40 u45 u51 u52 u54
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
            · exact kill91 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · exact kill107 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · exact kill90 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u51 u53
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill3 u0 u1 u8 u35 u39 u40 u52
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill120 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u51 u52
              · exact kill121 u1 u3 u6 u8 u12 u14 u16 u33 u40 u45 u51 u52 u54
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill119 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52
              · exact kill96 u1 u6 u8 u16 u17 u19 u20 u25 u27 u30 u33 u40 u45 u51 u52 u54
              · exact kill112 u1 u3 u6 u8 u12 u16 u33 u36 u40 u45 u48 u50 u51 u52 u53
            · exact kill92 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
            · exact kill110 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u53
            · exact kill108 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill3 u0 u1 u8 u35 u39 u40 u52
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill120 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u51 u52
              · exact kill121 u1 u3 u6 u8 u12 u14 u16 u33 u40 u45 u51 u52 u54
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill119 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52
              · exact kill96 u1 u6 u8 u16 u17 u19 u20 u25 u27 u30 u33 u40 u45 u51 u52 u54
              · exact kill113 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52 u53
            · exact kill93 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
          · exact kill98 u1 u3 u6 u8 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u51 u54
          · exact kill102 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u54
          · exact kill100 u1 u6 u8 u13 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u54
          · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
            · exact kill89 u1 u2 u6 u7 u8 u33 u40 u42 u51 u53
            · exact kill106 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill3 u0 u1 u8 u35 u39 u40 u52
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill129 u1 u3 u8 u13 u17 u33 u35 u38 u40 u45 u51 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill118 u0 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53
              · exact kill126 u1 u6 u8 u12 u16 u33 u40 u42 u45 u51 u52 u53 u54
              · exact kill123 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill119 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52
              · exact kill101 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u52 u54
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
            · exact kill91 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · exact kill107 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · exact kill90 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u51 u53
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill3 u0 u1 u8 u35 u39 u40 u52
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill129 u1 u3 u8 u13 u17 u33 u35 u38 u40 u45 u51 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill120 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u51 u52
              · exact kill127 u0 u1 u6 u8 u33 u40 u45 u51 u52 u54
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill119 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52
              · exact kill101 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u52 u54
              · exact kill112 u1 u3 u6 u8 u12 u16 u33 u36 u40 u45 u48 u50 u51 u52 u53
            · exact kill92 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
            · exact kill110 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u53
            · exact kill108 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill3 u0 u1 u8 u35 u39 u40 u52
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill129 u1 u3 u8 u13 u17 u33 u35 u38 u40 u45 u51 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill120 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u51 u52
              · exact kill127 u0 u1 u6 u8 u33 u40 u45 u51 u52 u54
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill119 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52
              · exact kill101 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u52 u54
              · exact kill113 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52 u53
            · exact kill93 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
          · exact kill94 u1 u6 u8 u13 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u54
          · exact kill99 u0 u1 u6 u8 u33 u40 u45 u51 u54
          · exact kill95 u1 u6 u8 u13 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u54
          · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
            · exact kill89 u1 u2 u6 u7 u8 u33 u40 u42 u51 u53
            · exact kill106 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
              · exact kill3 u0 u1 u8 u35 u39 u40 u52
              · exact kill5 u1 u2 u3 u7 u10 u33 u52
              · exact kill128 u1 u3 u8 u13 u17 u33 u35 u37 u40 u45 u51 u52 u54
              · exact kill17 u1 u2 u7 u33 u52
              · exact kill9 u1 u2 u3 u6 u8 u52
              · exact kill118 u0 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53
              · exact kill125 u0 u1 u6 u8 u33 u40 u45 u51 u52 u54
              · exact kill122 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill18 u0 u1 u6 u8 u10 u52
              · exact kill119 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52
              · exact kill97 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u52 u54
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
            · exact kill91 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · exact kill107 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
            · exact kill90 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u51 u53
            · exact kill124 u1 u6 u8 u33 u37 u40 u49 u50 u51 u53 u54
            · exact kill92 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
            · exact kill110 u1 u2 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u53
            · exact kill108 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
            · exact kill156 u1 u6 u8 u33 u36 u38 u40 u49 u50 u51 u53 u54
            · exact kill93 u1 u6 u8 u16 u19 u20 u25 u27 u30 u33 u40 u41 u45 u49 u50 u51 u53
          · exact kill103 u1 u6 u8 u13 u16 u19 u20 u25 u27 u30 u33 u40 u45 u51 u54
      · exact kill41 u0 u1 u3 u6 u8 u19 u24 u30
    · rcases u30 with u30 | u30
      · rcases u51 with u51 | u51
        · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
          · exact kill149 u0 u1 u8 u14 u18 u19 u54
          · exact kill227 u1 u2 u3 u7 u10 u12 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · exact kill3 u0 u1 u8 u35 u39 u40 u52
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill7 u1 u6 u8 u10 u12 u15 u17 u19 u20 u25 u27 u30 u33 u34 u40 u45 u47 u48 u51 u52
            · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill8 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u42 u47 u48 u51 u52 u53
              · exact kill146 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill115 u1 u3 u6 u8 u12 u14 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill148 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill145 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill177 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill143 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u53
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill147 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill181 u1 u6 u8 u10 u33 u36 u40 u43 u45 u48 u52
            · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill11 u1 u6 u8 u10 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u42 u47 u48 u51 u52 u53
              · exact kill137 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill142 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill141 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill183 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u51 u52 u53
              · exact kill140 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill178 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill138 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill134 u1 u6 u8 u10 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill139 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u48 u50 u52 u53
          · exact kill225 u1 u2 u3 u7 u12 u54
          · exact kill167 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u54
          · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · exact kill3 u0 u1 u8 u35 u39 u40 u52
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill283 u0 u1 u3 u8 u15 u16 u17 u35 u38 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill7 u1 u6 u8 u10 u12 u15 u17 u19 u20 u25 u27 u30 u33 u34 u40 u45 u47 u48 u51 u52
            · exact kill189 u1 u2 u3 u6 u8 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill8 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u42 u47 u48 u51 u52 u53
              · exact kill146 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill123 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill148 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill145 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill163 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill143 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u53
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill147 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill181 u1 u6 u8 u10 u33 u36 u40 u43 u45 u48 u52
            · exact kill162 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill11 u1 u6 u8 u10 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u42 u47 u48 u51 u52 u53
              · exact kill137 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill142 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill141 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill183 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u51 u52 u53
              · exact kill140 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill155 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill138 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill134 u1 u6 u8 u10 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill139 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u48 u50 u52 u53
          · exact kill216 u1 u2 u3 u6 u8 u12 u15 u19 u20 u25 u27 u30 u54
          · exact kill190 u1 u2 u3 u8 u54
          · exact kill230 u1 u2 u3 u6 u8 u12 u15 u19 u20 u25 u27 u30 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · exact kill3 u0 u1 u8 u35 u39 u40 u52
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill278 u1 u3 u8 u10 u33 u35 u37 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill7 u1 u6 u8 u10 u12 u15 u17 u19 u20 u25 u27 u30 u33 u34 u40 u45 u47 u48 u51 u52
            · exact kill191 u1 u2 u3 u6 u8 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill8 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u42 u47 u48 u51 u52 u53
              · exact kill146 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill122 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill148 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill145 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill164 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill143 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u53
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill147 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill181 u1 u6 u8 u10 u33 u36 u40 u43 u45 u48 u52
            · exact kill160 u1 u2 u3 u6 u8 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill11 u1 u6 u8 u10 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u42 u47 u48 u51 u52 u53
              · exact kill137 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill142 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill141 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill183 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u51 u52 u53
              · exact kill140 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill154 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill138 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill134 u1 u6 u8 u10 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill139 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u48 u50 u52 u53
          · exact kill229 u1 u2 u3 u6 u8 u12 u15 u19 u20 u25 u27 u30 u54
        · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
          · exact kill149 u0 u1 u8 u14 u18 u19 u54
          · exact kill175 u1 u2 u5 u7 u12 u33 u40 u45 u51 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · exact kill3 u0 u1 u8 u35 u39 u40 u52
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill132 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u43 u45 u48 u52
            · exact kill121 u1 u3 u6 u8 u12 u14 u16 u33 u40 u45 u51 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill88 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u42 u51 u53
              · exact kill146 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill115 u1 u3 u6 u8 u12 u14 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill144 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
              · exact kill148 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill145 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill177 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill143 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u53
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill147 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill133 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u51 u52
            · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill88 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u42 u51 u53
              · exact kill137 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill142 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill141 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill112 u1 u3 u6 u8 u12 u16 u33 u36 u40 u45 u48 u50 u51 u52 u53
              · exact kill140 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill178 u1 u6 u8 u12 u15 u17 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill138 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill134 u1 u6 u8 u10 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill139 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u48 u50 u52 u53
          · exact kill174 u0 u1 u8 u12 u33 u40 u45 u51 u54
          · exact kill167 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u54
          · exact kill172 u0 u1 u6 u8 u12 u15 u19 u22 u24 u27 u33 u40 u45 u51 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · exact kill3 u0 u1 u8 u35 u39 u40 u52
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill129 u1 u3 u8 u13 u17 u33 u35 u38 u40 u45 u51 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill132 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u43 u45 u48 u52
            · exact kill127 u0 u1 u6 u8 u33 u40 u45 u51 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill88 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u42 u51 u53
              · exact kill146 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill123 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill144 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
              · exact kill148 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill145 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill163 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill143 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u53
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill147 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill133 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u51 u52
            · exact kill162 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill88 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u42 u51 u53
              · exact kill137 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill142 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill141 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill112 u1 u3 u6 u8 u12 u16 u33 u36 u40 u45 u48 u50 u51 u52 u53
              · exact kill140 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill155 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill138 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill134 u1 u6 u8 u10 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill139 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u48 u50 u52 u53
          · exact kill153 u1 u3 u6 u8 u12 u13 u19 u20 u25 u27 u30 u33 u40 u45 u51 u54
          · exact kill99 u0 u1 u6 u8 u33 u40 u45 u51 u54
          · exact kill166 u1 u6 u8 u10 u12 u15 u19 u22 u24 u27 u33 u40 u45 u51 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · exact kill3 u0 u1 u8 u35 u39 u40 u52
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill128 u1 u3 u8 u13 u17 u33 u35 u37 u40 u45 u51 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill132 u1 u2 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u43 u45 u48 u52
            · exact kill125 u0 u1 u6 u8 u33 u40 u45 u51 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill88 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u42 u51 u53
              · exact kill146 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill122 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill144 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u51 u53
              · exact kill148 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill145 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill164 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill143 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u38 u40 u41 u45 u48 u50 u53
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill147 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill133 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u51 u52
            · exact kill160 u1 u2 u3 u6 u8 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill88 u1 u2 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u42 u51 u53
              · exact kill137 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill136 u0 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u40 u45 u53
              · exact kill142 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill141 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill112 u1 u3 u6 u8 u12 u16 u33 u36 u40 u45 u48 u50 u51 u52 u53
              · exact kill140 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill154 u1 u6 u8 u12 u16 u19 u20 u25 u27 u30 u33 u36 u40 u52 u53 u54
              · exact kill138 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill134 u1 u6 u8 u10 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill139 u1 u6 u8 u12 u13 u17 u19 u20 u25 u27 u30 u33 u36 u40 u41 u45 u48 u50 u52 u53
          · exact kill168 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u30 u33 u40 u45 u51 u54
      · rcases u51 with u51 | u51
        · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
          · exact kill3 u0 u1 u8 u35 u39 u40 u52
          · exact kill5 u1 u2 u3 u7 u10 u33 u52
          · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
            · exact kill149 u0 u1 u8 u14 u18 u19 u54
            · exact kill227 u1 u2 u3 u7 u10 u12 u54
            · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
            · exact kill225 u1 u2 u3 u7 u12 u54
            · exact kill219 u1 u6 u7 u8 u54
            · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
            · exact kill282 u1 u3 u8 u15 u16 u17 u19 u24 u30 u33 u35 u37 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill21 u1 u3 u8 u13 u15 u17 u33 u35 u38 u40 u42 u47 u48 u51 u52 u53 u54
              · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
              · exact kill250 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u33 u40 u42 u53 u54
              · exact kill238 u1 u6 u7 u33 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill204 u1 u3 u8 u13 u17 u33 u35 u38 u40 u41 u45 u46 u48 u51 u52 u53
              · exact kill246 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u33 u37 u40 u48 u51 u53 u54
              · exact kill205 u1 u3 u8 u13 u17 u33 u35 u38 u40 u41 u45 u48 u51 u52 u53
              · exact kill240 u1 u6 u8 u10 u12 u19 u24 u30 u33 u40 u53
              · exact kill242 u1 u3 u8 u15 u16 u17 u19 u24 u30 u33 u35 u37 u40 u41 u45 u48 u51 u52 u53
              · exact kill187 u1 u3 u8 u13 u15 u17 u33 u35 u38 u40 u48 u51 u52 u53 u54
              · exact kill203 u1 u2 u3 u8 u13 u17 u33 u35 u40 u41 u45 u49 u51 u52 u53
            · exact kill190 u1 u2 u3 u8 u54
            · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
            · exact kill278 u1 u3 u8 u10 u33 u35 u37 u52 u54
            · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
          · exact kill17 u1 u2 u7 u33 u52
          · exact kill9 u1 u2 u3 u6 u8 u52
          · exact kill38 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u41 u46 u48 u51 u52
          · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
            · exact kill6 u1 u3 u6 u8 u13 u17 u33 u40 u42 u47 u48 u51 u52 u53
            · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill149 u0 u1 u8 u14 u18 u19 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill250 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u33 u40 u42 u53 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
            · exact kill238 u1 u6 u7 u33 u40 u45 u53
            · exact kill182 u1 u2 u3 u6 u8 u53
            · exact kill194 u1 u2 u3 u6 u8 u12 u16 u33 u40 u41 u45 u48 u51 u52 u53
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill149 u0 u1 u8 u14 u18 u19 u54
              · exact kill226 u1 u2 u3 u8 u12 u16 u33 u40 u48 u51 u52 u53 u54
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill220 u1 u2 u3 u6 u8 u12 u13 u33 u40 u48 u51 u52 u53 u54
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill215 u1 u2 u3 u6 u8 u15 u33 u40 u48 u51 u52 u53 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
            · exact kill198 u1 u2 u3 u6 u8 u12 u16 u33 u40 u41 u45 u48 u51 u52 u53
            · exact kill240 u1 u6 u8 u10 u12 u19 u24 u30 u33 u40 u53
            · exact kill251 u1 u3 u6 u8 u12 u16 u19 u24 u30 u33 u40 u41 u45 u48 u51 u52 u53
            · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
              · exact kill131 u1 u3 u6 u8 u14 u16 u33 u40 u41 u46 u48 u50 u52 u53 u54
              · exact kill227 u1 u2 u3 u7 u10 u12 u54
              · exact kill179 u1 u2 u3 u6 u8 u17 u52 u54
              · exact kill225 u1 u2 u3 u7 u12 u54
              · exact kill219 u1 u6 u7 u8 u54
              · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill189 u1 u2 u3 u6 u8 u52 u54
              · exact kill248 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u33 u37 u40 u48 u51 u53 u54
              · exact kill190 u1 u2 u3 u8 u54
              · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
              · exact kill191 u1 u2 u3 u6 u8 u52 u54
              · exact kill223 u1 u2 u3 u6 u8 u15 u33 u40 u48 u51 u52 u53 u54
            · exact kill249 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u45 u49 u51 u53
          · exact kill39 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u46 u48 u51 u52
          · exact kill18 u0 u1 u6 u8 u10 u52
          · exact kill83 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u41 u46 u48 u50 u52
          · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
            · exact kill149 u0 u1 u8 u14 u18 u19 u54
            · exact kill227 u1 u2 u3 u7 u10 u12 u54
            · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
            · exact kill225 u1 u2 u3 u7 u12 u54
            · exact kill219 u1 u6 u7 u8 u54
            · exact kill222 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
            · exact kill212 u1 u2 u6 u8 u10 u52 u54
            · exact kill247 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u33 u40 u41 u46 u48 u51 u52 u54
            · exact kill190 u1 u2 u3 u8 u54
            · exact kill244 u1 u2 u3 u6 u8 u12 u15 u19 u22 u24 u27 u54
            · exact kill160 u1 u2 u3 u6 u8 u52 u54
            · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
          · exact kill243 u1 u6 u8 u12 u19 u24 u30 u33 u34 u36 u40 u41 u46 u48 u51 u52
        · rcases u54 with u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54 | u54
          · exact kill149 u0 u1 u8 u14 u18 u19 u54
          · exact kill175 u1 u2 u5 u7 u12 u33 u40 u45 u51 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · exact kill3 u0 u1 u8 u35 u39 u40 u52
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill20 u1 u3 u8 u13 u17 u35 u38 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill84 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u41 u46 u48 u50 u52
            · exact kill121 u1 u3 u6 u8 u12 u14 u16 u33 u40 u45 u51 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill85 u1 u6 u8 u12 u19 u24 u30 u33 u34 u40 u43 u46 u48 u50 u52 u53
              · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
              · exact kill115 u1 u3 u6 u8 u12 u14 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill238 u1 u6 u7 u33 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill231 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u43 u45 u49 u53
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill236 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u45 u49 u50 u53
              · exact kill240 u1 u6 u8 u10 u12 u19 u24 u30 u33 u40 u53
              · exact kill239 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u44 u45 u48 u50 u52 u53
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill237 u1 u3 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u48 u50 u52 u53
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill83 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u41 u46 u48 u50 u52
            · exact kill176 u1 u3 u8 u10 u12 u14 u16 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill37 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u42 u43 u48 u52 u53
              · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill235 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill231 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u43 u45 u49 u53
              · exact kill112 u1 u3 u6 u8 u12 u16 u33 u36 u40 u45 u48 u50 u51 u52 u53
              · exact kill232 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill240 u1 u6 u8 u10 u12 u19 u24 u30 u33 u40 u53
              · exact kill234 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill134 u1 u6 u8 u10 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill233 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
          · exact kill174 u0 u1 u8 u12 u33 u40 u45 u51 u54
          · exact kill219 u1 u6 u7 u8 u54
          · exact kill172 u0 u1 u6 u8 u12 u15 u19 u22 u24 u27 u33 u40 u45 u51 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · exact kill3 u0 u1 u8 u35 u39 u40 u52
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill129 u1 u3 u8 u13 u17 u33 u35 u38 u40 u45 u51 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill84 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u41 u46 u48 u50 u52
            · exact kill127 u0 u1 u6 u8 u33 u40 u45 u51 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill85 u1 u6 u8 u12 u19 u24 u30 u33 u34 u40 u43 u46 u48 u50 u52 u53
              · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
              · exact kill123 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill238 u1 u6 u7 u33 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill231 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u43 u45 u49 u53
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill236 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u45 u49 u50 u53
              · exact kill240 u1 u6 u8 u10 u12 u19 u24 u30 u33 u40 u53
              · exact kill239 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u44 u45 u48 u50 u52 u53
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill237 u1 u3 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u48 u50 u52 u53
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill83 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u41 u46 u48 u50 u52
            · exact kill212 u1 u2 u6 u8 u10 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill37 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u42 u43 u48 u52 u53
              · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill235 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill231 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u43 u45 u49 u53
              · exact kill112 u1 u3 u6 u8 u12 u16 u33 u36 u40 u45 u48 u50 u51 u52 u53
              · exact kill232 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill240 u1 u6 u8 u10 u12 u19 u24 u30 u33 u40 u53
              · exact kill234 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill134 u1 u6 u8 u10 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill233 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
          · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
            · exact kill86 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u42 u51 u53
            · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
            · exact kill152 u1 u6 u8 u12 u13 u16 u33 u40 u42 u45 u51 u53 u54
            · exact kill238 u1 u6 u7 u33 u40 u45 u53
            · exact kill182 u1 u2 u3 u6 u8 u53
            · exact kill231 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u43 u45 u49 u53
            · exact kill151 u1 u6 u8 u12 u13 u16 u33 u40 u45 u49 u50 u51 u53 u54
            · exact kill236 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u45 u49 u50 u53
            · exact kill240 u1 u6 u8 u10 u12 u19 u24 u30 u33 u40 u53
            · exact kill254 u0 u1 u6 u8 u12 u19 u24 u30 u33 u40 u41 u45 u49 u50 u53
            · exact kill252 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u33 u40 u49 u50 u51 u53 u54
            · exact kill253 u1 u6 u8 u12 u15 u19 u20 u24 u25 u27 u29 u30 u33 u40 u41 u45 u49 u50 u53 u54
          · exact kill99 u0 u1 u6 u8 u33 u40 u45 u51 u54
          · exact kill166 u1 u6 u8 u10 u12 u15 u19 u22 u24 u27 u33 u40 u45 u51 u54
          · rcases u52 with u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52 | u52
            · exact kill3 u0 u1 u8 u35 u39 u40 u52
            · exact kill5 u1 u2 u3 u7 u10 u33 u52
            · exact kill128 u1 u3 u8 u13 u17 u33 u35 u37 u40 u45 u51 u52 u54
            · exact kill17 u1 u2 u7 u33 u52
            · exact kill9 u1 u2 u3 u6 u8 u52
            · exact kill84 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u41 u46 u48 u50 u52
            · exact kill125 u0 u1 u6 u8 u33 u40 u45 u51 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill85 u1 u6 u8 u12 u19 u24 u30 u33 u34 u40 u43 u46 u48 u50 u52 u53
              · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
              · exact kill122 u1 u3 u6 u8 u12 u16 u33 u36 u40 u46 u48 u50 u52 u53 u54
              · exact kill238 u1 u6 u7 u33 u40 u45 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill231 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u43 u45 u49 u53
              · exact kill116 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill236 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u45 u49 u50 u53
              · exact kill240 u1 u6 u8 u10 u12 u19 u24 u30 u33 u40 u53
              · exact kill239 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u44 u45 u48 u50 u52 u53
              · exact kill117 u1 u3 u6 u8 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill237 u1 u3 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u48 u50 u52 u53
            · exact kill18 u0 u1 u6 u8 u10 u52
            · exact kill83 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u41 u46 u48 u50 u52
            · exact kill160 u1 u2 u3 u6 u8 u52 u54
            · rcases u53 with u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53 | u53
              · exact kill37 u1 u3 u6 u8 u12 u19 u24 u30 u33 u34 u40 u42 u43 u48 u52 u53
              · exact kill199 u1 u2 u3 u7 u10 u33 u40 u45 u53
              · exact kill114 u1 u6 u8 u12 u16 u33 u36 u40 u41 u46 u48 u50 u52 u53
              · exact kill235 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill182 u1 u2 u3 u6 u8 u53
              · exact kill231 u1 u3 u6 u8 u12 u19 u24 u30 u33 u40 u41 u43 u45 u49 u53
              · exact kill112 u1 u3 u6 u8 u12 u16 u33 u36 u40 u45 u48 u50 u51 u52 u53
              · exact kill232 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill240 u1 u6 u8 u10 u12 u19 u24 u30 u33 u40 u53
              · exact kill234 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
              · exact kill134 u1 u6 u8 u10 u12 u16 u33 u36 u40 u48 u50 u52 u53
              · exact kill233 u1 u6 u8 u12 u19 u24 u30 u33 u36 u40 u41 u45 u46 u48 u50 u52 u53
          · exact kill245 u1 u3 u6 u8 u12 u15 u19 u20 u25 u27 u29 u54
#print axioms impossible
end FourTests
set_option linter.unusedVariables true

-- ===== Select14 =====
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
namespace Hyper.Fourteen
open Stability FourTests
section
variable {k t x y z g r f : Int}

def Region (k t x y z : Int) : Prop :=
  Initial k t x y z ∨ (Initial k t y x z ∧ 1 ≤ k-t+z-y+1 ∧ 2*(y-x) ≤ 6*t-5*k)

theorem reverse {h c a p q i j o : Int} (ini : Initial k t x y z)
    (l : Response k t x y z h c a p q i j o) : Region k t y x z := by
  unfold Response at l
  dsimp only at l
  refine .inr ⟨ini,l.1,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,up,_⟩ := ini
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := l
  omega

theorem easy (h : Region k t x y z) :
    2*x ≥ 2*t-k ∧ 2*y ≥ 2*t-k ∧ y ≤ 2*t-k ∧ 0 ≤ t ∧ 0 ≤ k ∧
    t ≤ x+(k-y-z)+y := by
  unfold Region at h
  unfold Initial at h
  omega

theorem guards (h : Region k t x y z) (c : R11.Choice k t x y z g r f) :
    1 ≤ x ∧ 0 ≤ k-x-y ∧ 0 ≤ k-y-z ∧ 0 ≤ k-x-z ∧
    0 ≤ g ∧ 0 ≤ f ∧ g+f ≤ z ∧ 0 ≤ r ∧ r ≤ x ∧
    k-x+1+z-g ≤ t ∧ y+r+z-f ≤ t ∧ x-r+(k-x-y) < x ∧
    k-y-z+f ≤ 2*t-k ∧ k-z+f+x-1 ≤ 5*t-3*k ∧ g ≤ f ∧
    y+(k-x-z)+g ≤ t ∧ x+(k-y-z)+g+f ≤ t := by
  rcases c with ⟨_,_,_⟩
  unfold Region at h
  unfold Initial at h
  rcases h with h|h <;> omega

theorem extra (h : Region k t x y z) (c : R11.Choice k t x y z g r f) :
    y+f+(k-x-z) ≤ t ∧ 3*k-3*t+f-1 ≤ t ∧
    (g ≠ 0 → g = k-t+z-x+1 ∧ y ≤ k+z-t ∧ x+k-y-z ≤ t) := by
  rcases c with ⟨_,_,_⟩
  unfold Region at h
  unfold Initial at h
  rcases h with h|h <;> omega

theorem short {p q : Int} (h : Region k t x y z) (c : R11.Choice k t x y z g r f)
    (hx : x ≤ p) (hp : p ≤ k-y-z+f) (hq : q < x) (hq0 : 0 ≤ q)
    (fail : ¬ Fits449 k t p y q) (fail2 : ¬ Fits449 k t y p q) :
    q ≤ p+y-3*t+2*k-1 := by
  have gd := guards h c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,j1,j2,_⟩ := gd
  have ee := easy h
  apply Classical.byContradiction
  intro hn
  by_cases a : p ≥ y
  · by_cases zq : y ≥ q
    · apply fail
      apply fit449 <;> omega
    apply fail
    apply mirror449
    apply fit449 <;> omega
  · apply fail2
    apply fit449 <;> omega
end
open Select Pack7 Back
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat} {g r f : Int}

theorem forced (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (hf : F ∈ H)
    (yEq : (cap C B).length = y)
    (early : Weak H x y) (base : Region k t x y z)
    (cc : R11.Choice k t x y z g r f)
    (miss : Miss (cap C B) F)
    (hp : ((cap C F).length : Int) ≤ (k:Int)-y-z+f) (hq : (cap B F).length < x) :
    x ≤ (cap C F).length ∧
    ((cap B F).length : Int) ≤ ((cap C F).length : Int)+y-3*t+2*k-1 := by
  have bc := inclen (un B hb).1 (un C hc).1
  have hx := early B hb C hc F hf (swap miss) (by omega) hq
  have ne := no449 un (liftLocal loc) av hb hf hc (swap (turn (swap miss)))
  rw [bc, yEq, inclen (un F hf).1 (un C hc).1] at ne
  have ne2 := no449 un (liftLocal loc) av hf hb hc (turn (swap miss))
  rw [bc, yEq, inclen (un F hf).1 (un C hc).1, inclen (un F hf).1 (un B hb).1] at ne2
  exact ⟨hx,short base cc (by omega) hp (by omega) (by omega) ne ne2⟩

theorem twoRefined (un : Uniform H k) (loc : LocalSets H 7) (av : Avoid H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xEq : (cap E B).length = x) (yEq : (cap C B).length = y) (zEq : (cap C E).length = z)
    (early : Weak H x y) (base : Region k t x y z)
    (cc : R11.Choice k t x y z g r f) :
    ∃ G ∈ H, ∃ F ∈ H, Miss (cap C B) G ∧ Miss (D B C E) G ∧
    ((cap (cap C E) G).length : Int) ≤ g ∧ Miss (cap C B) F ∧
    Miss (cap (cap E B) G) F ∧ Miss (cap (cap C E) G) F ∧
    ((cap (cap C E) F).length : Int) ≤ f ∧ (cap B F).length < x ∧
    ((cap (cap C E) F).length : Int) ≤
        max 0 ((y:Int)+z+max ((k:Int)-x-y+1) ((cap B G).length : Int)-t) ∧
    (cap B G).length < x := by
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨ld,lu,lv⟩ := basic bn cn en good
  obtain ⟨hx,hd,h0,h1,ng,nf,gf,nr,rx,cg,cf,weak,h2,h3,gf',h4,h5⟩ := guards base cc
  clear h0 h1 h2 h3 h4 h5 el lv hd
  have cost : (cap C B).length + (D B C E).length + ((cap E B).length - (x-1)) +
      ((cap C E).length - g.toNat) ≤ t := by omega
  obtain ⟨G,hg,gx,gd,gy,gz⟩ := chooseG av (nd en) (nd cn) cost
  clear cost cg
  have ⟨ag,bg,ex⟩ := tracePair bn cn en (un G hg).1 gx
  clear ex
  have d0 := disjoint gd
  have ug := sizes (U C B E) G
  have capg : ((cap C G).length : Int) ≤ (k:Int)-y-z+g := by omega
  have ⟨_,ql⟩ := forced un loc av hb hc hg yEq early base cc gx (by omega) (by omega)
  clear ug bg cl lu gf'
  have rr := cc.reserve
  have r1 : 3*(k:Int)-3*t-z+g-1 ≤ r := by rw [rr]; exact Int.le_max_right _ _
  have qg : (cap B G).length < x := by omega
  let r' := max ((k:Int)-x-y+1) ((cap B G).length : Int)
  let f' := max 0 ((y:Int)+z+r'-t)
  have rd : (k:Int)-x-y+1 ≤ r' := Int.le_max_left _ _
  have rq : ((cap B G).length:Int) ≤ r' := Int.le_max_right _ _
  have rl : r' ≤ r := by unfold r'; omega
  have fl : f' ≤ f := by have := cc.second; unfold f'; omega
  have f1 : (y:Int)+z+r'-t ≤ f' := Int.le_max_right _ _
  have f0 : 0 ≤ f' := Int.le_max_left _ _
  clear rr capg ql r1 gy
  have yroom : (cap (cap E B) G).length + ((x:Int)-r').toNat ≤ (cap E B).length := by omega
  clear d0 ag
  have zroom : (cap (cap C E) G).length + f'.toNat ≤ (cap C E).length := by omega
  have cost' : (cap C B).length + ((cap E B).length - ((x:Int)-r').toNat) +
      ((cap C E).length - f'.toNat) ≤ t := by omega
  obtain ⟨F,hf,fx,fy,fz,af,bf⟩ := chooseF av (nd en) (nd cn) yroom zroom cost'
  clear cost' zroom yroom cf gf nr
  have df := sizes (D B C E) F
  have q := trace bn en fx
  have j : ((cap (cap C E) F).length : Int) ≤ f' := by omega
  exact ⟨G,hg,F,hf,gx,gd,by omega,fx,fy,fz,by omega,by omega,j,qg⟩

end Hyper.Fourteen

-- ===== Response14 =====
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
namespace Hyper.Fourteen
open Select Pack7 FourTests
variable {α : Type} [DecidableEq α]
variable {k t : Nat} {B C E F G : List α} {H : List (List α)}
variable {x y z : Nat}

theorem build (un : Uniform H k) (loc : LocalSets H 7) (bad : ¬TauLE H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H)
    (good : Miss (cap C E) B)
    (xe : (cap E B).length = x) (ye : (cap C B).length = y) (ze : (cap C E).length = z)
    (early : Back.Weak H x y) (base : Region k t x y z) :
    ∃ G ∈ H, ∃ F ∈ H, Miss (cap C B) G ∧ Miss (D B C E) G ∧
    ((cap (cap C E) G).length : Int) ≤ (k:Int)-t+z-x+1 ∧ Miss (cap C B) F ∧
    Response k t x y z (cap B G).length (cap C G).length (cap (V E B C) G).length
      (cap C F).length (cap B F).length (cap (cap E B) F).length
      (cap (cap C E) F).length (cap (V E B C) F).length := by
  have av := avoid_of_not (fun h : Bound H t => bad (liftBound h))
  obtain ⟨g,r,f,cc⟩ := R11.existChoice k t x y z
  obtain ⟨G,hg,F,hf,gx,gd,gz,fx,fy,fz,jf,qx,rule,hh⟩ :=
    twoRefined un loc av hb hc he good xe ye ze early base cc
  obtain ⟨bn,_⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨fn,fl⟩ := un F hf
  obtain ⟨gn,gl⟩ := un G hg
  obtain ⟨_,lu,lv⟩ := basic bn cn en good
  obtain ⟨fb,fc,fv⟩ := tracePair bn cn en fn fx
  obtain ⟨_,gc,gv⟩ := tracePair bn cn en gn gx
  have uf := sizes (U C B E) F
  have ug := sizes (U C B E) G
  have vf := sizes (V E B C) F
  have vg := sizes (V E B C) G
  have cf : ((cap C F).length : Int) ≤ (k:Int)-y-z+(cap (cap C E) F).length := by clear xe gz jf qx rule hh el fl gl lv fb fv gc gv ug vf vg; omega
  have cg : ((cap C G).length : Int) ≤ (k:Int)-y-z+g := by clear xe jf qx rule hh el fl gl lv fb fc fv gv uf vf vg cf; omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,gf,left,right⟩ := guards base cc
  obtain ⟨pay,qt,cond⟩ := extra base cc
  obtain ⟨xp,qs⟩ := forced un loc av hb hc hf ye early base cc fx (by clear xe ye ze gz qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cg gf left right pay qt; omega) qx
  obtain ⟨xc,hs⟩ := forced un loc av hb hc hg ye early base cc gx (Int.le_trans cg (Int.add_le_add_left gf _)) hh
  have qcap : ((cap B F).length:Int)+z ≤ t := by clear xe ye ze gz qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cg gf left right pay xp xc hs; omega
  obtain ⟨nz,five,four⟩ := Back.lower un loc bad hb hc he hg hf good gx gd gz fx fy fz
    xe ye ze left (by clear xe ye ze gz qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left pay qt xp qs xc hs qcap; omega) (by clear xe ye ze gz qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right qt xp qs xc hs qcap; omega) qcap
  obtain ⟨ge,suf,suf'⟩ := cond nz
  have low : g ≥ 1 := by clear xe ye ze gz jf qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap five four suf suf'; have := cc.first; omega
  have oj : ((cap (V E B C) F).length : Int) ≤ (k:Int)-x-z := by clear ye gz jf qx rule hh cl fl gl lu fb fc fv gc gv uf ug vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low; omega
  have ex : 2*(t:Int) < (k:Int)+z+(cap (cap E B) F).length+(cap (cap C E) F).length+
       (cap (V E B C) F).length := by
    apply Int.lt_of_not_ge
    intro h
    have rev := Switch13.revZ cn en F
    have ez := inclen cn en
    apply bad
    exact Cover551.close (x:=y) (y:=x) (z:=z) (j:=(cap (cap C E) F).length)
      (o:=(cap (V E B C) F).length) un loc hb he hc hf (swap good) fx
      (by clear xe ze gz jf qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj h rev ez; omega) (by clear ye ze gz jf qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj h rev ez; omega) (by clear xe ye gz jf qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj h rev; omega) rfl (by clear xe ye ze gz jf qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj h ez; omega) rfl rfl (by clear xe ye ze gz jf qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf' low oj rev ez; omega) qcap (by clear xe ye ze gz jf qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf low oj h rev ez; omega) h
  have so := sizes (cap (V E B C) F) G
  have sn : (V E B C).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup en)
  have si : (cap (cap (V E B C) F) G).length ≤ (cap (V E B C) G).length := by
    apply List.Nodup.length_le_of_subset (nd (nd sn))
    intro v hv
    exact inc.mpr ⟨(inc.mp (inc.mp hv).1).1,(inc.mp hv).2⟩
  refine ⟨G,hg,F,hf,gx,gd,by clear xe ye ze jf qx rule hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four suf suf' low oj so si ex; omega,fx,?_⟩
  unfold Response
  dsimp only
  have jq : ((cap (cap C E) F).length:Int) ≤ (k:Int)-t+z-x+1 ∨
      ((cap (cap C E) F).length:Int) ≤ (y:Int)+z+(cap B G).length-t := by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four suf suf' low oj so si ex; omega
  clear rule
  refine ⟨by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four suf suf' oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf gf left right pay qt xp qs xc qcap nz five four suf suf' low oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs hs qcap nz five four ge suf suf' low oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf gf left right pay qt xp qs xc hs qcap nz five four suf suf' low oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc qcap nz five four ge suf suf' low oj so si ex; omega,
      by clear ye gz jf qx hh cl fl gl lu fb fc fv gc gv uf ug vf cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl lu lv fb fc fv gc uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj so si ex; omega,
      jq,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt qs xc hs qcap nz five four ge suf suf' low oj so si ex; omega,
      cf,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cg gf left right pay qt xp xc hs qcap nz five four ge suf suf' low oj so si ex; omega,
      by clear xe ye ze gz jf qx hh cl el gl lu lv fb fc gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five four ge suf suf' low oj so si ex; omega,
      oj,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz four suf suf' low oj so ex; omega,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz four suf suf' low oj si ex; omega,
      ex,
      by clear xe ye ze gz jf qx hh cl el fl gl lu lv fb fc fv gc gv uf ug vf vg cf cg gf left right pay qt xp qs xc hs qcap nz five ge suf suf' low oj so si ex; omega⟩

#print axioms build
end Hyper.Fourteen

-- ===== CrossB =====
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
namespace Hyper.Fourteen
open Select Pack7 Round11 Pivot FourTests
variable {α : Type} [DecidableEq α] {H : List (List α)} {k t s : Nat}
variable {B C E A G W : List α}
theorem charge (un : Uniform H k) (loc : LocalSets H 7) (bad : ¬TauLE H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H) (hw : W ∈ H)
    (good : Miss (cap C E) B) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (_cg : (cap E B).length ≤ (cap C G).length)
    (wy : Miss (cap E B) W) (wu : Miss (U C B E) W) (wg : Miss (cap (cap C E) G) W)
    (l : (cap C B).length + (V E B C).length + (cap (cap C E) G).length ≤ t)
    (r : (cap (cap C B) W).length + (cap (cap E B) G).length +
      (cap (cap C E) G).length + (cap (cap C E) W).length ≤ t) :
    (cap (V E B C) W).length + 4*t + (cap E B).length ≤
      3*k + (cap C B).length + 2*(cap (cap C E) G).length + (cap B G).length + (cap (V E B C) G).length := by
  have av := avoid_of_not (fun b : Bound H t => bad (liftBound b))
  have w := unionBound un loc he hb hw wy bad
  obtain ⟨bw,_,ew⟩ := traceH (F:=[]) un hb hc he hw good wy wu
  have bd : (cap B W).length = (cap (cap C B) W).length + (cap (D B C E) W).length := by
    have clearF : ∀ l : List α, l.filter (fun _ => false) = [] := by intro l; induction l <;> simp_all only [List.filter_cons_of_neg, List.filter_nil, Bool.false_eq_true, not_false_eq_true]
    simpa [cap,diff,clearF] using bw
  have tr := tracePair (un B hb).1 (un C hc).1 (un E he).1 (un G hg).1 gx
  have gl := (un G hg).2
  have vg := sizes (V E B C) G
  apply Classical.byContradiction
  intro h
  exact fiveG loc av hb hc he hg hw good gx gd wy wu wg (by omega) r (by omega)

theorem budget {K T X Y Z H₀ a m n e r : Int}
    (hn : ¬ Blocked K T X Y Z H₀ a m n e r)
    (hh : H₀ ≤ 4*(K-T)-X) :
    let g := K-T+Z-X+1
    let b := Y+a+2*g+H₀+3*K-X-4*T
    ∃ w d : Int, 0 ≤ w ∧ 0 ≤ d ∧ K-n-m-e ≤ w+d ∧ X+(K-Y-Z)+g+r+w ≤ T ∧
       X+K+w+H₀+g ≤ 2*T ∧ K+n ≤ T+X+m ∧ m+(K-X-Z)+d ≤ T ∧
       K+n+b+d ≤ 2*T ∧ K+2*m+2*d ≤ 2*T := by
  unfold Blocked at hn
  dsimp only at hn ⊢
  let g := K-T+Z-X+1
  let w := min (6*T-5*K-g) (T-X-(K-Y-Z)-g-r)
  refine ⟨w,max 0 (K-n-m-e-w),?_⟩
  unfold w g
  omega

theorem block {x y z : Nat} {j : Int} (un : Uniform H k) (loc : LocalSets H 7)
    (bad : ¬TauLE H t)
    (hb : B ∈ H) (hc : C ∈ H) (he : E ∈ H) (hg : G ∈ H) (ha : A ∈ H)
    (good : Miss (cap C E) B) (gx : Miss (cap C B) G) (gd : Miss (D B C E) G)
    (ay : Miss (cap E B) A)
    (xe : (cap E B).length = x) (ye : (cap C B).length = y) (ze : (cap C E).length = z)
    (gz : ((cap (cap C E) G).length : Int) ≤ (k:Int)-t+z-x+1)
    (az : ((cap (cap E C) A).length : Int) ≤ j)
    {p q i u o : Int}
    (resp : Response k t x y z (cap B G).length (cap C G).length
       (cap (V E B C) G).length p q i u o)
    (reg : Region k t x y z) :
    Blocked k t x y z (cap B G).length (cap (V E B C) G).length
      (cap B A).length (cap E A).length (cap (U C B E) A).length j := by
  apply Classical.byContradiction
  intro no
  unfold Response at resp
  dsimp only at resp
  obtain ⟨pos,_,hh,cg,_⟩ := resp
  obtain ⟨w,d,w0,d0,leak,cnt,rt,base,pay,tot,spl⟩ := budget no hh
  clear no
  have lft : (y:Int)+((k:Int)-x-z)+((k:Int)-t+z-x+1) ≤ t := by
    obtain ⟨g,r,f,c⟩ := R11.existChoice k t x y z
    have gt := (guards reg c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := c.first
    clear xe ye ze gz az pos hh cg w0 d0 leak cnt rt base pay tot spl; omega
  have rr := (easy reg).2.2.2.2.2
  have av := avoid_of_not (fun b : Bound H t => bad (liftBound b))
  obtain ⟨bn,bl⟩ := un B hb
  obtain ⟨cn,cl⟩ := un C hc
  obtain ⟨en,el⟩ := un E he
  obtain ⟨an,al⟩ := un A ha
  obtain ⟨_,lu,lv⟩ := basic bn cn en good
  have r1 := Switch13.measure bn cn en an ay
  have r2 := Switch13.revZ cn en A
  have r3 := inclen bn en
  have r5 := trace bn en gx
  obtain ⟨W,hw,wy,wu,wg,wa,wr,cut⟩ := mark (s:=w.toNat) (G:=G) (B:=B) (E:=E)
    av cn an (by clear pos hh cg d0 leak rt base pay tot spl lft rr bl el al lv r1 r3 r5; omega) (by clear gz az pos hh cg w0 d0 leak cnt rt base pay tot spl lft bl el al lv r1 r2 r3 r5; omega)
  have vn := charge un loc bad hb hc he hg hw good gx gd (by clear ye ze gz az pos hh w0 d0 leak cnt rt base pay tot spl lft rr bl cl el al lu lv r1 r2 r3 r5 wr cut; omega) wy wu wg (by clear az pos hh cg w0 d0 leak cnt rt base pay tot spl rr bl cl al lu r1 r2 r3 r5 wr cut; omega) (by clear az pos hh cg d0 leak cnt base pay tot spl lft rr bl el al lv r1 r2 r3 wr; omega)
  obtain ⟨sub,all⟩ := overlap an wu wa
  have vm := sizes (V E B C) W
  have yw : Miss (cap B E) W := fun i hi => wy i (inc.mpr (inc.mp hi).symm)
  exact bad <| Pivot.cover un loc hb he ha hw (swap ay) yw (by clear ye ze gz az pos hh cg w0 d0 leak cnt rt pay tot spl lft rr bl cl el al lu lv r1 r2 r5 wr cut vn sub all vm; omega) (by clear ye gz az pos hh cg cnt rt base tot spl lft rr bl cl lu r2 r3 r5 cut vn sub; omega) (by clear ze az pos hh cg cnt rt base pay spl lft rr bl cl el lu lv r2 r3 r5 cut sub vm; omega) (by clear xe ye ze gz az pos hh cg cnt rt base pay tot lft rr bl cl el lu lv r2 r3 r5 cut vn all vm; omega)
#print axioms block
end Hyper.Fourteen

-- ===== End14 =====
set_option maxHeartbeats 3000000
namespace Hyper.Fourteen
open Pack7 FourTests
theorem finite {α : Type} [DecidableEq α] {H : List (List α)} {k t : Nat}
    (un : Uniform H k) (loc : LocalSets H 7) (hk : 2 ≤ k)
    (rate : 37*k ≤ 44*t) : TauLE H t := by
  by_cases old : 16*k ≤ 19*t
  · exact Switch13.finite un loc hk old
  have big : 3 ≤ k := by omega
  have near : 6*t ≥ 5*k+2 := by omega
  have lim : t ≤ k := by omega
  apply Classical.byContradiction
  intro bad
  obtain ⟨C,hc,E,he,B,hb,good,early,inp,wk⟩ := Back.reduction2 un loc bad big (.inl near) lim
  have ini : Initial k t (cap E B).length (cap C B).length (cap C E).length :=
    ⟨inp.big,by omega,by omega,inp.xy,inp.yz,inp.nz,inp.lex,Stability.lowerY inp,
      by have := Stability.constraints inp; omega⟩
  have reg : Region k t (cap E B).length (cap C B).length (cap C E).length := .inl ini
  have weak : Back.Weak H (cap E B).length (cap C B).length := by
    intro U hu V hv W hw ok hy hx
    exact early U hu V hv W hw ok (.inl (by omega)) hx
  have ez := inclen (un E he).1 (un C hc).1
  obtain ⟨G,hg,F,hf,gx,gd,gz,fx,first⟩ := build un loc bad hb hc he good rfl rfl rfl weak reg
  have rev := reverse ini first
  obtain ⟨I,hi,J,hj,iy,id',iz,jy,second⟩ := build un loc bad hb he hc (swap good) rfl rfl ez wk rev
  have a := block un loc bad hb hc he hg hi good gx gd iy rfl rfl rfl gz iz first reg
  have b := block un loc bad hb hc he hg hj good gx gd jy rfl rfl rfl gz (Int.le_refl _) first reg
  have c := block un loc bad hb he hc hi hg (swap good) iy id' gx rfl rfl ez iz gz second rev
  have d := block un loc bad hb he hc hi hf (swap good) iy id' fx rfl rfl ez iz (Int.le_refl _) second rev
  exact impossible ini first second a b c d

#print axioms finite
end Hyper.Fourteen

theorem erdos644_bound_37_44 {α : Type} {k : Nat} (hk : 2 ≤ k)
    (H : (α → Prop) → Prop)
    (rank : ∀ A, H A → ∃ L : List α, L.Nodup ∧ L.length = k ∧ ∀ p, A p ↔ p ∈ L)
    (local7 : ∀ e : Fin 7 → α → Prop, (∀ i, H (e i)) →
      ∃ p q : α, ∀ i, e i p ∨ e i q) :
    ∃ X : List α, X.Nodup ∧ 44 * X.length ≤ 37*k+43 ∧ ∀ A, H A → ∃ p ∈ X, A p := by
  classical
  have h : Hyper.Arbitrary.Transversal H ((37*k+43)/44) :=
    Hyper.Arbitrary.transfer rank local7 (fun _ un loc => Hyper.Fourteen.finite un loc hk (by omega))
  obtain ⟨X,d,l,a⟩ := h
  exact ⟨X,d,by omega,a⟩
#print erdos644_bound_37_44
#print axioms erdos644_bound_37_44
