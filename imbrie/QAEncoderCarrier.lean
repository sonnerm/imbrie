import imbrie.QAEncoderPrimitive
import imbrie.QAEncoderSchedule
import imbrie.QAEncoderJumps

/-! # The ideal pass through a word and a shell carrier

The carrier is an ordinary word whose sole net displacement is at the
principal. Each connector visits the appropriate side of the principal
before making its own diagonal reading.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Trace
open Thread
variable {L m : ℕ} {U : Finset ℤ} {p u v : Config L} {o : Bool}

def endpoint (sd : ℕ → Bool) (u v : Config L) (i : Fin m) : Config L :=
  if sd (i.val+1) then u else v

def endpoints (sd : ℕ → Bool) (u v w : Config L) : Fin (m+1) → Config L :=
  Fin.cases w (endpoint sd u v)

theorem carrier_history (sd : ℕ → Bool) (u v : Config L) :
    History (fun _ _ _ => True) univ u v sd
      (endpoints (m := m) sd u v u) (endpoints sd u v v) := by
  constructor
  · intro _ _; trivial
  · intro i _
    rw [Fin.sum_univ_succ]
    simp only [endpoints, Fin.cases_succ, Fin.cases_zero, sub_self, ite_self, sum_const_zero,
      add_zero]
    cases i using Fin.cases with
    | zero => simp [Prior]
    | succ k =>
      cases he : sd (k.val+1) <;> simp [Prior, QPBXEncF.pbF, endpoint, he, Ne.symm (Fin.succ_ne_zero k)]
  · rw [Fin.sum_univ_succ]
    simp [endpoints]

theorem outside {x : Fin L} (hx : (x.val : ℤ) ∈ U) {a : QPBXTC.CLEx L}
    {S : Finset (Fin L)} {z z' : Config L} (h : oriented o (Slot S z z' (Path a)) u v)
    (hn : (x.val : ℤ) ∉ QPBXEncF.reachF U a.toL) : v x = u x := by
  cases o with
  | false => exact (fixed U x hx a u v h.2.2 hn).symm
  | true => exact fixed U x hx a v u h.2.2 hn

def focus (g : QPBXEncF.Gd) (pos : List ℕ) : QPBXEncF.Gd :=
  ⟨fun t => g.ori (pos ++ t), fun t => g.side (pos ++ t),
   fun t => g.chI (pos ++ t), fun t => g.chO (pos ++ t)⟩

theorem focus_child (g : QPBXEncF.Gd) (pos : List ℕ) (i : ℕ) :
    child (focus g pos) i = focus g (pos ++ [i]) := by
  simp [child, focus, List.append_assoc]

def Local (cells : QPCodex.CellRule.Cells L) (p : Config L) (U : Finset ℤ) (g : QPBXEncF.Gd)
    (a : QPBXT.LEx L) (pos : List ℕ) (u v : Config L) : Prop :=
  ∀ c, Realizes U (QPBXEncF.usubF a) p u v (code cells (fun _ => p) U g a pos c)

variable {cells : QPCodex.CellRule.Cells L} {g : QPBXEncF.Gd} {pos : List ℕ}

theorem entry_empty (a : QPBXT.LEx L) (z z' : Config L)
    (h : Local cells p U g a pos u v) (c : ℤ) :
    Realizes U (QPBXEncF.usubF a) p u v (slot (g.ori pos) (QPBXT.img (∅ : Finset (Fin L)))
      (QPBXT.tgt ∅ z p) (QPBXT.tgt ∅ z' p) (code cells (fun _ => p) U g a pos
        (cursor c (QPBXT.img (∅ : Finset (Fin L)))))) := by
  rw [QPBXEncFChk.img_empty']
  exact empty_slot _ _ _ (h _)

theorem empty_wordFactor {a : QPBXTC.CLEx L} (z z' : Config L) (c : ℤ)
    (hc : Colleague a) (hp : Program a o ∅ (focus g pos) u v)
    (h : Local cells p U g a.toL pos u v) :
    Realizes U (QPBXEncF.usubF a.toL) p u v
      (wordFactor cells (fun _ => p) U g pos a.toL ∅ z z' c
        (code cells (fun _ => p) U g a.toL pos)) := by
  have he := no_jump hc hp (cells pos) U ∅
  simp only [jump, focus, List.append_nil] at he
  unfold wordFactor
  rw [he]
  exact zero_jump (entry_empty _ _ _ h c)

theorem diagonal_wordFactor {a : QPBXTC.CLEx L} (z z' : Config L) (c : ℤ)
    (hc : Connector a) (hp : Program a false (changeSet u v) (focus g pos) v v)
    (h : Local cells p U g a.toL pos v v) :
    Realizes U (QPBXEncF.usubF a.toL) p u u
      (wordFactor cells (fun _ => p) U g pos a.toL ∅ z z' c
        (code cells (fun _ => p) U g a.toL pos)) := by
  have he := jump_connector hc hp (cells pos) U
  simp only [jump, focus, List.append_nil] at he
  unfold wordFactor
  rw [he]
  exact connector (entry_empty _ _ _ h c)

theorem seed_subset (cc : ℝ) (S₀ : Finset (Fin L)) (z₀ z₀' : Config L) (a : QPBXT.LEx L)
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → QPBXT.LEx L) :
    QPBXEncF.usubF a ⊆ QPBXEncF.usubF (.word cc S₀ z₀ z₀' a m S z z' as) :=
  fun _ hx => mem_union_left _ (mem_union_right _ hx)

theorem factor_subset (cc : ℝ) (S₀ : Finset (Fin L)) (z₀ z₀' : Config L) (a : QPBXT.LEx L)
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → QPBXT.LEx L) (i : Fin m) :
    QPBXEncF.usubF (as i) ⊆ QPBXEncF.usubF (.word cc S₀ z₀ z₀' a m S z z' as) :=
  fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ hx⟩)

theorem word_local (cc : ℝ) (z₀ z₀' : Config L) (a : QPBXT.LEx L)
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → QPBXT.LEx L)
    {b d : Fin (m+1) → Config L} {R : Fin (m+1) → Route L}
    (hh : History R univ u v (fun i => g.side (pos ++ [i])) b d)
    (hu : QPBXEncF.usubF (.word cc ∅ z₀ z₀' a m S z z' as) ⊆ U)
    (hseed : Local cells p U g a (pos ++ [0]) (b 0) (d 0))
    (hfac : ∀ i : Fin m, ∀ c : ℤ, Realizes U (QPBXEncF.usubF (as i)) p (b i.succ) (d i.succ)
      (wordFactor cells (fun _ => p) U g (pos ++ [i.val + 1]) (as i) (S i) (z i) (z' i) c
        (code cells (fun _ => p) U g (as i) (pos ++ [i.val+1]))))
    (hseed_fixed : ∀ x : Fin L, (x.val : ℤ) ∈ U → (x.val : ℤ) ∉ QPBXEncF.reachF U a → d 0 x = b 0 x)
    (hfac_fixed : ∀ i : Fin m, ∀ x : Fin L, (x.val : ℤ) ∈ U →
      (x.val : ℤ) ∉ QPBXEncF.reachF U (as i) → d i.succ x = b i.succ x) :
    Local cells p U g (.word cc ∅ z₀ z₀' a m S z z' as) pos u v := by
  intro c
  let D : Fin (m+1) → Finset ℤ := Fin.cases (QPBXEncF.usubF a) (fun i => QPBXEncF.usubF (as i))
  rw [code]
  refine realizes_schedule hh (QPBXEncFInj.rchW U ∅ a S as) (QPBXEncFInj.ancW c ∅ a S as) D ?_ ?_ hu ?_ ?_
  · intro j
    cases j using Fin.cases with
    | zero => exact seed_subset _ _ _ _ _ _ _ _ _
    | succ i => exact factor_subset _ _ _ _ _ _ _ _ _ i
  · intro j
    cases j using Fin.cases with
    | zero => exact fun _ hx => mem_union_right _ (slots_reach U a hx)
    | succ i => exact fun _ hx => mem_union_right _ (slots_reach U (as i) hx)
  · intro j x hx hn
    cases j using Fin.cases with
    | zero => exact hseed_fixed x hx (fun h => hn (mem_union_right _ h))
    | succ i => exact hfac_fixed i x hx (fun h => hn (mem_union_right _ h))
  · intro j
    cases j using Fin.cases with
    | zero => exact entry_empty _ _ _ hseed _
    | succ i => exact hfac i _

end QAEncoder.Trace
