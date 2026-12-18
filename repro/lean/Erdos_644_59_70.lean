/- Erdős #644, Part I. The unrestricted upper bound ceil((59k+2(k mod 2))/70).
   Keven Crick · kevencrick@icloud.com · 18 December 2026
   [verified] Lean 4.37.0, Init only. Run lean Erdos_644_59_70.lean
   Review the expanded final statement erdos644_bound_59_70 at the end.
   The bound leaves the 3/4 conjecture open.
   Provenance: the strategy of minimizing a triple and four early mask supports
   come from skyvegetable666, github.com/skyvegetable666/erdos-644-11-over-13
   (revision 671f726). See Proof.md for the distinction and the proof guide.
-/
import Init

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
