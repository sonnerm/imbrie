import imbrie.QPBXLabEnc
import imbrie.QPBXMEx
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec

/-! # QPBXLabRunCex · `labO` still pays the hull once per nested level (synthetic exhibit)

Round of 2026-12-08, package **C9'' LAB-RUN-O truth check**; work order `BX_workorder9_labrun.md`.

**What this shows.** The two-pass encoder `QPBXLab.toTermO` removes the ADJOINT re-payment of
`toTermC` (`QPBXLab.toTermO_win_chain`). It does not remove the HULL re-payment: a labeled slot's
adjusting port is ONE window from the first to the last changed site (`QPBXT.portOf`), so two label
changes at the two ends of a slot cost the whole slot, and they are re-paid at every nested level
whose pair differs from the inner one there.

**The term** (`chainR n d p`, `L = n + 3` sites): `d` nested shell nodes, each labeled on ALL sites
(`S = univ`, as `stdPlanC` labels a shell's principal on `σ.S`), separated by `conj Pm` nodes
(unlabeled, as in `stdPlanC`), over an opaque leaf (the all-ones matrix). `Pm` flips the two END
sites `0` and `n + 2` (a permutation; in a run: the cell unitaries `T_{c'}` of two born cells, CARRY
fails there). Level pairs alternate between `(∅, {1})` and `({0, n+2}, {0, 1, n+2})` (as changed-site
sets against plus `= 0`), so consecutive levels differ by the conjugation only: at most `3` changed
sites per level.

**Proved (on the actual `flO`, `slotO`, `LEx.lEval`):**
* `lEval_chainR_ne`: every such term is NONVANISHING (it would be a surviving term);
* `labO_chainR`: `labO = 2 d (n + 3) + 1` at depth `d + 1` (the greedy orientation is forced at
  every level; each inner entry and each outer exit pays the hull `n + 3` of `{0, n + 2}`);
* `labHull_chainR`: `labHull = (d + 1)(n + 3)`; so `labO ≥ labHull` once `d ≥ 1`
  (`labHull_le_labO_chainR`): on such terms the two-pass encoder is no better than the old bound.
* `win_toTermO_chainR`: the window bits of `toTermO` are `4 d (n + 3) + 2`.

Whether an actual run produces such nested terms (two separated changed cells inside every nested
window, at every stage) is NOT shown here; see the work order §2. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXM QPBXW QPT2Cat QPT2Code QPBXT

namespace QPBXLabRun

/-! ## 1. Slot arithmetic with indicator running labels -/

/-- The running label that is `true` exactly on `A`. -/
def rS (A : Finset ℤ) : ℤ → Bool := fun x => decide (x ∈ A)

theorem rS_empty : rS ∅ = fun _ => false := by
  funext x; simp [rS]

theorem chargeOf_rS (R T W : Finset ℤ) (hR : R ⊆ W) (hT : T ⊆ W) :
    chargeOf (rS R) W T = symmDiff R T := by
  ext x
  unfold chargeOf rS
  rw [Finset.mem_filter, Finset.mem_symmDiff]
  constructor
  · rintro ⟨_, h⟩
    by_cases a : x ∈ R <;> by_cases b : x ∈ T <;> simp_all
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨hR a, by simp [a, b]⟩
    · exact ⟨hT a, by simp [a, b]⟩

theorem flipSet_rS (R T : Finset ℤ) : flipSet (rS R) (symmDiff R T) = rS T := by
  funext x
  simp only [flipSet, rS, Finset.mem_symmDiff]
  by_cases a : x ∈ R <;> by_cases b : x ∈ T <;> simp [a, b]

/-- **An adjusting port costs exactly the hull of its charge.** -/
theorem winF_portOf (c : ℤ) (ch : Finset ℤ) :
    QPBXFlow.winF (portOf c ch) = QPBXFlow.hullLen ch := by
  unfold portOf QPBXFlow.hullLen
  split_ifs with h
  · rw [QPBXFlow.winF_port, List.length_ofFn]
  · rw [QPBXFlow.winF_port]; rfl

/-- **One labeled slot, exactly**, when the running label is an indicator on the slot. -/
theorem slotO_rS (c : ℤ) (W R T T' : Finset ℤ) (hR : R ⊆ W) (hT : T ⊆ W) (hT' : T' ⊆ W)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (o : Bool) (ho : QPBXLab.adjO (rS R) W T T' = o) (w : ℕ) (Rout : Finset ℤ) (hRout : Rout ⊆ W)
    (hin : ∀ c', QPBXFlow.winL (inner c' (rS (if o then T' else T))).1 = w ∧
      (inner c' (rS (if o then T' else T))).2.2 = rS Rout) :
    QPBXFlow.winL (QPBXLab.slotO c (rS R) W T T' inner rows).1 =
        QPBXFlow.hullLen (symmDiff R (if o then T' else T)) + w +
          QPBXFlow.hullLen (symmDiff Rout (if o then T else T')) ∧
      (QPBXLab.slotO c (rS R) W T T' inner rows).2.2 = rS (if o then T else T') := by
  have hA : (if o then T' else T) ⊆ W := by cases o <;> simpa
  have hB : (if o then T else T') ⊆ W := by cases o <;> simpa
  unfold QPBXLab.slotO
  simp only
  rw [ho, chargeOf_rS R _ W hR hA, flipSet_rS]
  obtain ⟨hw, hout⟩ := hin (if h : W.Nonempty then W.min' h else c)
  rw [hout, chargeOf_rS Rout _ W hRout hB, flipSet_rS]
  refine ⟨?_, rfl⟩
  rw [QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_nil, QPBXLab.winF_node,
    QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXFlow.winL_cons, QPBXFlow.winL_nil,
    QPBXLab.winL_mk, hw, winF_portOf, winF_portOf]
  ring

/-- **An unlabeled slot is transparent** (no port, the running label passes). -/
theorem slotO_nil (c : ℤ) (r : ℤ → Bool)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    QPBXFlow.winL (QPBXLab.slotO c r ∅ ∅ ∅ inner rows).1 = QPBXFlow.winL (inner c r).1 ∧
      (QPBXLab.slotO c r ∅ ∅ ∅ inner rows).2.2 = (inner c r).2.2 := by
  have hch : ∀ r' : ℤ → Bool, chargeOf r' ∅ ∅ = ∅ := fun r' => by simp [chargeOf]
  have hfl : ∀ r' : ℤ → Bool, flipSet r' ∅ = r' := fun r' => by funext x; simp [flipSet]
  have hadj : QPBXLab.adjO r ∅ ∅ ∅ = false := by simp [QPBXLab.adjO]
  unfold QPBXLab.slotO
  simp only [hadj, hch, hfl, Finset.not_nonempty_empty, dite_false, Bool.false_eq_true,
    ite_false]
  refine ⟨?_, by simp⟩
  rw [QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_nil, QPBXLab.winF_node,
    QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXFlow.winL_cons, QPBXFlow.winL_nil,
    winF_portOf]
  simp [QPBXFlow.hullLen]

/-! ## 2. The term -/

section Term
variable (n : ℕ)

/-- The two end sites. -/
def P0 : Finset (Fin (n + 3)) := {0, Fin.last (n + 2)}

/-- The entry changed-site set of a level of parity `p`. -/
def setT (p : Bool) : Finset (Fin (n + 3)) := if p then P0 n else ∅

/-- The exit changed-site set of a level of parity `p` (one more site, `1`). -/
def setT' (p : Bool) : Finset (Fin (n + 3)) := insert 1 (setT n p)

/-- The configuration that is `1` exactly on `A`. -/
def cfgS (A : Finset (Fin (n + 3))) : Config (n + 3) := fun s => if s ∈ A then 1 else 0

/-- The plus configuration (`0`) at every clock. -/
def plus0 : ℕ → Config (n + 3) := fun _ _ => 0

/-- The flip of the two end sites. -/
def flipP (u : Config (n + 3)) : Config (n + 3) :=
  fun s => if s ∈ P0 n then 1 - u s else u s

/-- Its permutation matrix (the conjugation between two nested levels). -/
def Pm : Op (n + 3) := Matrix.of fun u v => if u = flipP n v then 1 else 0

/-- The all-ones matrix (the opaque terminal). -/
def J1 : Op (n + 3) := Matrix.of fun _ _ => 1

/-- The tag of every shell (clock `0`). -/
def σR : SInfo (n + 3) := ⟨0, .base, 0, 1, Finset.univ, [], ∅⟩

/-- The kind of every shell (`c = 1`, `κ = 1`). -/
def kR : UKind (n + 3) := .shell (σR n) 1 (fun _ _ => 1) 0 Fin.elim0

/-- **The nested term**: `d` shells labeled on all sites, a `conj Pm` under each, over `J1`. -/
def chainR : ℕ → Bool → LEx (n + 3)
  | 0, _ => .opq (.leaf .start (J1 n))
  | d + 1, p => .un (kR n) Finset.univ (cfgS n (setT n p)) (cfgS n (setT' n p))
      (.un (.conj (Pm n)) ∅ 0 0 (chainR d (!p)))

/-! ### Integer images -/

/-- The end sites as integers. -/
def Z0 : Finset ℤ := {0, (n : ℤ) + 2}

def ZT (p : Bool) : Finset ℤ := if p then Z0 n else ∅

def ZT' (p : Bool) : Finset ℤ := insert 1 (ZT n p)

/-- The slot of every shell. -/
def Wn : Finset ℤ := img (Finset.univ : Finset (Fin (n + 3)))

theorem val_one : ((1 : Fin (n + 3)) : ℕ) = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

theorem mem_img' {S : Finset (Fin (n + 3))} {x : ℤ} :
    x ∈ img S ↔ ∃ s ∈ S, ((s : ℕ) : ℤ) = x := by
  simp [img]

theorem img_insert' (a : Fin (n + 3)) (S : Finset (Fin (n + 3))) :
    img (insert a S) = insert ((a : ℕ) : ℤ) (img S) := by
  ext x
  rw [mem_img', Finset.mem_insert, mem_img']
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨a, Finset.mem_insert_self _ _, rfl⟩
    · exact ⟨s, Finset.mem_insert_of_mem hs, rfl⟩

theorem img_single (a : Fin (n + 3)) : img ({a} : Finset (Fin (n + 3))) = {((a : ℕ) : ℤ)} := by
  ext x
  rw [mem_img', Finset.mem_singleton]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_singleton.1 hs]
  · rintro rfl
    exact ⟨a, Finset.mem_singleton_self _, rfl⟩

theorem img_empty : img (∅ : Finset (Fin (n + 3))) = ∅ := by
  ext x
  rw [mem_img']
  simp

theorem img_setT (p : Bool) : img (setT n p) = ZT n p := by
  cases p
  · simp only [setT, ZT, Bool.false_eq_true, ite_false]
    exact img_empty n
  · simp only [setT, ZT, ite_true, P0, Z0]
    rw [img_insert', img_single]
    simp

theorem img_setT' (p : Bool) : img (setT' n p) = ZT' n p := by
  rw [setT', ZT', ← img_setT, img_insert', val_one]
  rfl

theorem mem_Wn (x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ (n : ℤ) + 2) : x ∈ Wn n := by
  rw [Wn, mem_img']
  refine ⟨⟨x.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
  simp only
  omega

theorem ZT_sub (p : Bool) : ZT n p ⊆ Wn n := by
  intro x hx
  cases p
  · simp [ZT] at hx
  · simp only [ZT, Z0, ite_true, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_Wn n 0 le_rfl (by omega)
    · exact mem_Wn n _ (by omega) le_rfl

theorem ZT'_sub (p : Bool) : ZT' n p ⊆ Wn n := by
  intro x hx
  rw [ZT', Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · exact mem_Wn n 1 (by omega) (by omega)
  · exact ZT_sub n p hx

theorem tgt_cfgS (A : Finset (Fin (n + 3))) (k : ℕ) :
    tgt Finset.univ (cfgS n A) (plus0 n k) = img A := by
  unfold tgt
  congr 1
  ext s
  by_cases h : s ∈ A <;> simp [cfgS, plus0, h]

theorem tgt_empty (z p : Config (n + 3)) : tgt (∅ : Finset (Fin (n + 3))) z p = ∅ := by
  simp [tgt, img]

theorem slotPlus_kR : slotPlus (plus0 n) (kR n) = plus0 n 0 := rfl

/-! ### Hulls and symmetric differences -/

theorem hullLen_of (W : Finset ℤ) (a b : ℤ) (ha : a ∈ W) (hb : b ∈ W)
    (h : ∀ x ∈ W, a ≤ x ∧ x ≤ b) : QPBXFlow.hullLen W = (b - a).toNat + 1 := by
  have hne : W.Nonempty := ⟨a, ha⟩
  have hmin : W.min' hne = a :=
    le_antisymm (Finset.min'_le W a ha) (Finset.le_min' W hne a fun x hx => (h x hx).1)
  have hmax : W.max' hne = b :=
    le_antisymm (Finset.max'_le W hne b fun x hx => (h x hx).2) (Finset.le_max' W b hb)
  simp [QPBXFlow.hullLen, hne, hmin, hmax]

theorem hull_Z0 : QPBXFlow.hullLen (Z0 n) = n + 3 := by
  rw [hullLen_of (Z0 n) 0 ((n : ℤ) + 2) (by simp [Z0]) (by simp [Z0])]
  · omega
  · intro x hx
    simp only [Z0, Finset.mem_insert, Finset.mem_singleton] at hx
    omega

theorem hull_Z0' : QPBXFlow.hullLen (insert 1 (Z0 n)) = n + 3 := by
  rw [hullLen_of (insert 1 (Z0 n)) 0 ((n : ℤ) + 2) (by simp [Z0]) (by simp [Z0])]
  · omega
  · intro x hx
    simp only [Z0, Finset.mem_insert, Finset.mem_singleton] at hx
    omega

theorem hull_one : QPBXFlow.hullLen ({1} : Finset ℤ) = 1 := by
  simp [QPBXFlow.hullLen]

theorem hull_empty : QPBXFlow.hullLen (∅ : Finset ℤ) = 0 := by
  simp [QPBXFlow.hullLen]

theorem one_nmem_Z0 : (1 : ℤ) ∉ Z0 n := by
  simp only [Z0, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Entry of an inner level: the previous level left the other parity's entry set. -/
theorem sd_entry (p : Bool) : symmDiff (ZT n (!p)) (ZT n p) = Z0 n := by
  cases p <;> simp [ZT]

theorem sd_empty_left (A : Finset ℤ) : symmDiff ∅ A = A := by
  ext x; simp [Finset.mem_symmDiff]

theorem sd_one_right (A : Finset ℤ) (h : (1 : ℤ) ∉ A) : symmDiff A {1} = insert 1 A := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hx : x = 1
  · subst hx; simp [h]
  · simp [hx]

theorem sd_ins (A : Finset ℤ) (h : (1 : ℤ) ∉ A) : symmDiff A (insert 1 A) = {1} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hx : x = 1
  · subst hx; simp [h]
  · simp [hx]

theorem sd_ins_one (A : Finset ℤ) (h : (1 : ℤ) ∉ A) : symmDiff (insert 1 A) {1} = A := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hx : x = 1
  · subst hx; simp [h]
  · simp [hx]

theorem sd_one_ins (A : Finset ℤ) (h : (1 : ℤ) ∉ A) : symmDiff {1} (insert 1 A) = A := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hx : x = 1
  · subst hx; simp [h]
  · simp [hx]

theorem sd_entry' (p : Bool) : symmDiff (ZT n (!p)) (ZT' n p) = insert 1 (Z0 n) := by
  cases p
  · simp only [ZT, ZT', Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    rw [show (insert 1 ∅ : Finset ℤ) = {1} from rfl, sd_one_right _ (one_nmem_Z0 n)]
  · simp only [ZT, ZT', Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    exact sd_empty_left _

/-- Exit of the innermost level. -/
theorem sd_exit0 (p : Bool) : symmDiff (ZT n p) (ZT' n p) = {1} := by
  cases p
  · simp only [ZT, ZT', Bool.false_eq_true, ite_false]
    exact sd_empty_left _
  · simp only [ZT, ZT', ite_true]
    exact sd_ins _ (one_nmem_Z0 n)

/-- Exit of an outer level: the inner level left its exit set. -/
theorem sd_exit (p : Bool) : symmDiff (ZT' n (!p)) (ZT' n p) = Z0 n := by
  cases p
  · simp only [ZT, ZT', Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    rw [show (insert 1 ∅ : Finset ℤ) = {1} from rfl, sd_ins_one _ (one_nmem_Z0 n)]
  · simp only [ZT, ZT', Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    rw [show (insert 1 ∅ : Finset ℤ) = {1} from rfl, sd_one_ins _ (one_nmem_Z0 n)]

/-! ### `labO` -/

variable (val : KRow → ℝ) (keep : SInfo (n + 3) → KRow → Bool)

theorem flO_conj (a : LEx (n + 3)) (c : ℤ) (r : ℤ → Bool) :
    QPBXFlow.winL (QPBXLab.flO (plus0 n) val keep (.un (.conj (Pm n)) ∅ 0 0 a) c r).1 =
        QPBXFlow.winL (QPBXLab.flO (plus0 n) val keep a c r).1 ∧
      (QPBXLab.flO (plus0 n) val keep (.un (.conj (Pm n)) ∅ 0 0 a) c r).2.2 =
        (QPBXLab.flO (plus0 n) val keep a c r).2.2 := by
  rw [QPBXLab.flO, img_empty, tgt_empty]
  exact slotO_nil c r _ _

theorem flO_level (d : ℕ) (p : Bool) (c : ℤ) (R : Finset ℤ) :
    QPBXLab.flO (plus0 n) val keep (chainR n (d + 1) p) c (rS R) =
      QPBXLab.slotO c (rS R) (Wn n) (ZT n p) (ZT' n p)
        (fun c' r' => QPBXLab.flO (plus0 n) val keep (.un (.conj (Pm n)) ∅ 0 0 (chainR n d (!p)))
          c' r')
        (nodeRows (plus0 n) val keep (kR n) (cfgS n (setT n p)) (cfgS n (setT' n p))) := by
  conv_lhs => rw [chainR, QPBXLab.flO]
  rw [slotPlus_kR, tgt_cfgS, tgt_cfgS, img_setT, img_setT']
  rfl

/-- **Inner levels**: entered with the other parity's entry set, a chain of depth `d + 1` costs
`(2d + 1)(n + 3) + 1` and leaves its exit set. -/
theorem flO_inner : ∀ (d : ℕ) (p : Bool) (c : ℤ),
    QPBXFlow.winL (QPBXLab.flO (plus0 n) val keep (chainR n (d + 1) p) c (rS (ZT n (!p)))).1 =
        (2 * d + 1) * (n + 3) + 1 ∧
      (QPBXLab.flO (plus0 n) val keep (chainR n (d + 1) p) c (rS (ZT n (!p)))).2.2 =
        rS (ZT' n p)
  | 0, p, c => by
      have ho : QPBXLab.adjO (rS (ZT n (!p))) (Wn n) (ZT n p) (ZT' n p) = false := by
        simp only [QPBXLab.adjO, chargeOf_rS _ _ _ (ZT_sub n _) (ZT_sub n _),
          chargeOf_rS _ _ _ (ZT_sub n _) (ZT'_sub n _), sd_entry, sd_entry', hull_Z0, hull_Z0']
        simp
      rw [flO_level n val keep 0 p c _]
      have h := slotO_rS c (Wn n) (ZT n (!p)) (ZT n p) (ZT' n p) (ZT_sub n _) (ZT_sub n _)
        (ZT'_sub n _) _
        (nodeRows (plus0 n) val keep (kR n) (cfgS n (setT n p)) (cfgS n (setT' n p))) false ho 0
        (ZT n p) (ZT_sub n _) (fun c' => by
          have := flO_conj n val keep (chainR n 0 (!p)) c' (rS (ZT n p))
          simp only [Bool.false_eq_true, ite_false]
          rw [this.1, this.2]
          simp [chainR, QPBXLab.flO, QPBXFlow.winL_nil])
      simp only [Bool.false_eq_true, ite_false] at h
      rw [h.1, h.2, sd_entry, sd_exit0, hull_Z0, hull_one]
      exact ⟨by ring, rfl⟩
  | d + 1, p, c => by
      have ho : QPBXLab.adjO (rS (ZT n (!p))) (Wn n) (ZT n p) (ZT' n p) = false := by
        simp only [QPBXLab.adjO, chargeOf_rS _ _ _ (ZT_sub n _) (ZT_sub n _),
          chargeOf_rS _ _ _ (ZT_sub n _) (ZT'_sub n _), sd_entry, sd_entry', hull_Z0, hull_Z0']
        simp
      rw [flO_level n val keep (d + 1) p c _]
      have h := slotO_rS c (Wn n) (ZT n (!p)) (ZT n p) (ZT' n p) (ZT_sub n _) (ZT_sub n _)
        (ZT'_sub n _) _
        (nodeRows (plus0 n) val keep (kR n) (cfgS n (setT n p)) (cfgS n (setT' n p))) false ho
        ((2 * d + 1) * (n + 3) + 1) (ZT' n (!p)) (ZT'_sub n _) (fun c' => by
          have := flO_conj n val keep (chainR n (d + 1) (!p)) c' (rS (ZT n p))
          simp only [Bool.false_eq_true, ite_false]
          rw [this.1, this.2]
          have ih := flO_inner d (!p) c'
          rw [Bool.not_not] at ih
          exact ih)
      simp only [Bool.false_eq_true, ite_false] at h
      rw [h.1, h.2, sd_entry, sd_exit, hull_Z0]
      exact ⟨by ring, rfl⟩

/-- **`labO` of the nested term**: `2 d (n + 3) + 1` at depth `d + 1`, from the plus label. -/
theorem labO_chainR (q : ℤ) (d : ℕ) :
    QPBXLab.labO (plus0 n) val keep q (chainR n (d + 1) false) = 2 * d * (n + 3) + 1 := by
  have ho : QPBXLab.adjO (rS ∅) (Wn n) (ZT n false) (ZT' n false) = false := by
    simp only [QPBXLab.adjO, chargeOf_rS _ _ _ (Finset.empty_subset _) (ZT_sub n _),
      chargeOf_rS _ _ _ (Finset.empty_subset _) (ZT'_sub n _)]
    simp [ZT, ZT', QPBXFlow.hullLen]
  unfold QPBXLab.labO
  rw [← rS_empty]
  have hflo := flO_level n val keep d false q ∅
  rw [hflo]
  cases d with
  | zero =>
      have h := slotO_rS q (Wn n) ∅ (ZT n false) (ZT' n false) (Finset.empty_subset _)
        (ZT_sub n _) (ZT'_sub n _) _
        (nodeRows (plus0 n) val keep (kR n) (cfgS n (setT n false)) (cfgS n (setT' n false)))
        false ho 0 (ZT n false) (ZT_sub n _) (fun c' => by
          have := flO_conj n val keep (chainR n 0 (!false)) c' (rS (ZT n false))
          simp only [Bool.false_eq_true, ite_false]
          rw [this.1, this.2]
          simp [chainR, QPBXLab.flO, QPBXFlow.winL_nil])
      simp only [Bool.false_eq_true, ite_false] at h
      rw [h.1, sd_exit0]
      simp [ZT, QPBXFlow.hullLen]
  | succ d =>
      have h := slotO_rS q (Wn n) ∅ (ZT n false) (ZT' n false) (Finset.empty_subset _)
        (ZT_sub n _) (ZT'_sub n _) _
        (nodeRows (plus0 n) val keep (kR n) (cfgS n (setT n false)) (cfgS n (setT' n false)))
        false ho ((2 * d + 1) * (n + 3) + 1) (ZT' n true) (ZT'_sub n _) (fun c' => by
          have := flO_conj n val keep (chainR n (d + 1) (!false)) c' (rS (ZT n false))
          simp only [Bool.false_eq_true, ite_false]
          rw [this.1, this.2]
          exact flO_inner n val keep d true c')
      simp only [Bool.false_eq_true, ite_false] at h
      have hx := sd_exit n false
      simp only [Bool.not_false] at hx
      rw [h.1, hx]
      have : symmDiff (∅ : Finset ℤ) (ZT n false) = ∅ := by simp [ZT]
      rw [this, hull_empty, hull_Z0]
      ring

/-- **WIN at `toTermO`**: `4 d (n + 3) + 2` window bits. -/
theorem win_toTermO_chainR (q : ℤ) (piv : PX.FH.BirthRec → Bool) (d : ℕ) :
    ((QPT2Code.compile (QPBXLab.toTermO (plus0 n) val keep q piv (chainR n (d + 1) false)).flow).map
      wlen).sum = 4 * d * (n + 3) + 2 := by
  rw [QPBXLab.win_toTermO, labO_chainR]
  ring

/-- The old label mass of the term. -/
theorem labHull_chainR : ∀ (d : ℕ) (p : Bool),
    QPBXFlow.labHull (chainR n d p) = d * (n + 3)
  | 0, _ => by simp [chainR, QPBXFlow.labHull]
  | d + 1, p => by
      have hW : QPBXFlow.hullLen (img (Finset.univ : Finset (Fin (n + 3)))) = n + 3 := by
        change QPBXFlow.hullLen (Wn n) = n + 3
        rw [hullLen_of _ 0 ((n : ℤ) + 2) (mem_Wn n 0 le_rfl (by omega))
          (mem_Wn n _ (by omega) le_rfl)]
        · omega
        · intro x hx
          obtain ⟨s, _, rfl⟩ := (mem_img' n).1 hx
          have := s.isLt
          omega
      simp only [chainR, QPBXFlow.labHull, img_empty, hull_empty, hW, labHull_chainR d (!p)]
      ring

/-- **On these terms `labO` is not below the old label mass** (depth `≥ 2`). -/
theorem labHull_le_labO_chainR (q : ℤ) (d : ℕ) :
    QPBXFlow.labHull (chainR n (d + 2) false) ≤
      QPBXLab.labO (plus0 n) val keep q (chainR n (d + 2) false) := by
  rw [labO_chainR, labHull_chainR]
  nlinarith

end Term

/-! ## 3. Nonvanishing -/

section Nonvanishing
variable (n : ℕ)

theorem proj_univ_apply (z u : Config (n + 3)) :
    Agree Finset.univ z u ↔ u = z := by
  constructor
  · intro h; funext x; exact h x (Finset.mem_univ x)
  · rintro rfl x _; rfl

theorem cmp_univ_apply (a b : Config (n + 3)) (M : Op (n + 3)) (u v : Config (n + 3)) :
    QPBXW.cmp Finset.univ a b M u v = if u = a ∧ v = b then M a b else 0 := by
  simp only [QPBXW.cmp, QPBXW.proj, Matrix.diagonal_mul, Matrix.mul_diagonal, proj_univ_apply]
  by_cases h1 : u = a <;> by_cases h2 : v = b <;> simp [h1, h2]

theorem cmp_empty (a b : Config (n + 3)) (M : Op (n + 3)) :
    QPBXW.cmp (∅ : Finset (Fin (n + 3))) a b M = M := by
  have h : ∀ z : Config (n + 3), QPBXW.proj (∅ : Finset (Fin (n + 3))) z = 1 := by
    intro z
    ext u v
    simp [QPBXW.proj, Agree, Matrix.one_apply, Matrix.diagonal_apply]
  simp [QPBXW.cmp, h]

theorem flipP_flipP (u : Config (n + 3)) : flipP n (flipP n u) = u := by
  funext s
  unfold flipP
  by_cases h : s ∈ P0 n
  · simp only [h, ite_true]
    generalize u s = a
    fin_cases a <;> rfl
  · simp [h]

theorem conj_apply (M : Op (n + 3)) (u v : Config (n + 3)) :
    (Pm n * M * star (Pm n)) u v = M (flipP n u) (flipP n v) := by
  have h1 : ∀ x, (Pm n * M) u x = M (flipP n u) x := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single (flipP n u)]
    · simp [Pm, flipP_flipP]
    · intro y _ hy
      have : u ≠ flipP n y := fun h => hy (by rw [h, flipP_flipP])
      simp [Pm, this]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipP n v)]
  · rw [h1]
    simp [Pm, Matrix.star_apply, flipP_flipP]
  · intro y _ hy
    have : v ≠ flipP n y := fun h => hy (by rw [h, flipP_flipP])
    simp [Pm, Matrix.star_apply, this]
  · simp

theorem flipP_setT (p : Bool) : flipP n (cfgS n (setT n p)) = cfgS n (setT n (!p)) := by
  funext s
  unfold flipP cfgS
  cases p <;> by_cases h : s ∈ P0 n <;> simp [setT, h]

theorem flipP_setT' (p : Bool) : flipP n (cfgS n (setT' n p)) = cfgS n (setT' n (!p)) := by
  have h1 : (1 : Fin (n + 3)) ∉ P0 n := by
    simp only [P0, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg Fin.val h; rw [val_one] at this; simp at this
    · have := congrArg Fin.val h; rw [val_one] at this; simp at this
  funext s
  unfold flipP cfgS
  by_cases hs : s = 1
  · subst hs
    cases p <;> simp [setT', setT, h1]
  · cases p <;> by_cases h : s ∈ P0 n <;> simp [setT', setT, h, hs]

theorem cfgS_ne (p : Bool) : cfgS n (setT n p) ≠ cfgS n (setT' n p) := by
  have h1 : (1 : Fin (n + 3)) ∉ P0 n := by
    simp only [P0, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg Fin.val h; rw [val_one] at this; simp at this
    · have := congrArg Fin.val h; rw [val_one] at this; simp at this
  intro h
  have := congrFun h 1
  cases p <;> simp [cfgS, setT', setT, h1] at this

theorem kR_op_apply (N : Op (n + 3)) (u v : Config (n + 3)) :
    (kR n).op N u v = (1 / 2 : ℂ) * (N u v - star (N v u)) := by
  simp only [kR, UKind.op, PX.antisym, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul]
  push_cast
  ring

/-- **The level step**: a nested level halves the entry `(z, z′)` of the inner one. -/
theorem lEval_succ (d : ℕ) (p : Bool) :
    LEx.lEval (chainR n (d + 1) p) (cfgS n (setT n p)) (cfgS n (setT' n p)) =
      (1 / 2 : ℂ) * (Pm n * LEx.lEval (chainR n d (!p)) * star (Pm n))
        (cfgS n (setT n p)) (cfgS n (setT' n p)) := by
  have hne := cfgS_ne n p
  have e : LEx.lEval (chainR n (d + 1) p) = (kR n).op (QPBXW.cmp Finset.univ (cfgS n (setT n p))
      (cfgS n (setT' n p)) (Pm n * LEx.lEval (chainR n d (!p)) * star (Pm n))) := by
    show (kR n).op (QPBXW.cmp Finset.univ _ _ (Pm n * QPBXW.cmp ∅ 0 0 _ * star (Pm n))) = _
    rw [cmp_empty]
  rw [e, kR_op_apply, cmp_univ_apply, cmp_univ_apply]
  simp only [hne, Ne.symm hne, and_self, ite_true, ite_false, star_zero, sub_zero]

/-- **The `(z, z′)` entry of every nested term is `2^{−(d+1)}`.** -/
theorem lEval_chainR_entry : ∀ (d : ℕ) (p : Bool),
    LEx.lEval (chainR n (d + 1) p) (cfgS n (setT n p)) (cfgS n (setT' n p)) =
      ((1 / 2 : ℝ) ^ (d + 1) : ℝ)
  | 0, p => by
      rw [lEval_succ, conj_apply]
      simp [chainR, LEx.lEval, TEx.teval, TEx.forget, J1, Ex.eval]
  | d + 1, p => by
      rw [lEval_succ, conj_apply, flipP_setT, flipP_setT', lEval_chainR_entry d (!p)]
      push_cast
      ring

/-- **Every nested term is nonvanishing** (it would survive the filter of `ltsC`). -/
theorem lEval_chainR_ne (d : ℕ) (p : Bool) : LEx.lEval (chainR n (d + 1) p) ≠ 0 := by
  intro h
  have := lEval_chainR_entry n d p
  rw [h] at this
  simp only [Matrix.zero_apply] at this
  have h2 : ((1 / 2 : ℝ) ^ (d + 1) : ℝ) ≠ 0 := by positivity
  exact h2 (by exact_mod_cast this.symm)

end Nonvanishing

/-- **The exhibit** (headline): for every width `n + 3` and depth `d + 1`, the nested term is
nonvanishing, changes at most `3` sites per level, and the two-pass encoder pays `labO =
2 d (n + 3) + 1` (window bits `4 d (n + 3) + 2`), i.e. about twice the old label mass `labHull =
(d + 1)(n + 3)`: linear in depth × width, not in the number of changed sites. -/
theorem labO_cex (n d : ℕ) (val : KRow → ℝ) (keep : SInfo (n + 3) → KRow → Bool) (q : ℤ) :
    LEx.lEval (chainR n (d + 1) false) ≠ 0 ∧
      QPBXLab.labO (plus0 n) val keep q (chainR n (d + 1) false) = 2 * d * (n + 3) + 1 ∧
      QPBXFlow.labHull (chainR n (d + 1) false) = (d + 1) * (n + 3) :=
  ⟨lEval_chainR_ne n d false, labO_chainR n val keep q d, labHull_chainR n (d + 1) false⟩

end QPBXLabRun
