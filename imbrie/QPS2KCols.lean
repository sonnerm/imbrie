import imbrie.QPS2KData
import imbrie.QPS2JRun
import imbrie.I1RLDefs
import imbrie.QUNearDef

/-! The S2 step must retain the particular zero extension of old columns.
The unrestricted `StepRes` premise on enlarged columns does not retain it. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace QPS2K
open ImbrieModel PX PX.PW I1RLDefs QUNear QPS2

variable {L : ℕ}

def zeroExtend {α : Type*} (old : Finset QUO2aRun.Bix)
    (f : QUO2aRun.Bix → α → ℝ) (b : QUO2aRun.Bix) (x : α) : ℝ :=
  if b ∈ old then f b x else 0

def colWeight (old : Finset QUO2aRun.Bix) (W : ℝ) (b : QUO2aRun.Bix) : ℝ :=
  if b ∈ old then W else 0

theorem colWeight_nonneg (old : Finset QUO2aRun.Bix) {W : ℝ} (hW : 0 ≤ W)
    (b : QUO2aRun.Bix) : 0 ≤ colWeight old W b := by
  unfold colWeight
  split_ifs
  · exact hW
  · exact le_rfl

theorem zeroExtend_nonneg {α : Type*} (old : Finset QUO2aRun.Bix)
    {f : QUO2aRun.Bix → α → ℝ} (hf : ∀ b x, 0 ≤ f b x) (b : QUO2aRun.Bix) (x : α) :
    0 ≤ zeroExtend old f b x := by
  unfold zeroExtend
  split_ifs
  · exact hf b x
  · exact le_rfl

theorem zeroExtend_sum {α : Type*} {old cols : Finset QUO2aRun.Bix} (hsub : old ⊆ cols)
    (f : QUO2aRun.Bix → α → ℝ) (d : QUO2aRun.Bix → ℝ) (x : α) :
    ∑ b ∈ cols, zeroExtend old f b x * d b = ∑ b ∈ old, f b x * d b := by
  rw [← Finset.sum_subset hsub
    (fun b _ hb => by simp only [zeroExtend, hb, ↓reduceIte, zero_mul])]
  exact Finset.sum_congr rfl fun b hb => by simp only [zeroExtend, hb, ↓reduceIte]

/-- The input invariant supplies raw-pending scalar bounds because all pending
origins are nonempty.  No sector estimate is changed. -/
theorem colBounds_of_itemInvB {Z Z' : GState L} {W ε u : ℝ}
    {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
    {old : Finset QUO2aRun.Bix} {d : QUO2aRun.Bix → ℝ} {e : LocIso (UL L) Z Z'}
    {ua : QUO2aRun.Bix → Z.st.aIdx → ℝ} {uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ}
    {up : QUO2aRun.Bix → PSub (UL L) Z → ℝ} (hne : ∀ q, (Z.ori q).I.Nonempty)
    (h : ItemInvB W ε u Pf φ old d e ua uo up) {b : QUO2aRun.Bix} (hb : b ∈ old) :
    ColBounds Z W ε u Pf φ b (ua b) (uo b)
      (fun q => up b ⟨q, Finset.subset_univ _, hne q⟩) := by
  obtain ⟨ha, ho, hp, _, _, _, hea, heo, hep, hsa, hso, hsp⟩ := h
  refine ⟨ha b, ho b, fun q => hp b _, hea b hb, heo b hb, fun q => hep b hb _,
    hsa b hb, hso b hb, ?_⟩
  intro s
  let lift : Z.st.pend.idx → PSub (UL L) Z := fun q => ⟨q, Finset.subset_univ _, hne q⟩
  have hlift : Function.Injective lift := fun _ _ h => congrArg Subtype.val h
  calc
    ∑ q ∈ s, up b (lift q) = ∑ q ∈ s.image lift, up b q :=
      (Finset.sum_image (fun a _ c _ hac => hlift hac)).symm
    _ ≤ W * ε ^ (u * (Pf b : ℝ)) := hsp b hb _

/-- Chosen zero extensions have scalar bounds at `W` on old columns and at
exactly zero on fresh columns.  The latter fact is kept in the conclusion. -/
theorem colBounds_zeroExtend {Z Z' : GState L} {W ε u : ℝ}
    {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
    {old : Finset QUO2aRun.Bix} {d : QUO2aRun.Bix → ℝ} {e : LocIso (UL L) Z Z'}
    {ua : QUO2aRun.Bix → Z.st.aIdx → ℝ} {uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ}
    {up : QUO2aRun.Bix → PSub (UL L) Z → ℝ} (hne : ∀ q, (Z.ori q).I.Nonempty)
    (h : ItemInvB W ε u Pf φ old d e ua uo up) (b : QUO2aRun.Bix) :
    ColBounds Z (colWeight old W b) ε u Pf φ b (zeroExtend old ua b) (zeroExtend old uo b)
      (zeroExtend old (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) b) := by
  by_cases hb : b ∈ old
  · have e1 : zeroExtend old ua b = ua b := funext fun x => by
      simp only [zeroExtend, hb, ↓reduceIte]
    have e2 : zeroExtend old uo b = uo b := funext fun x => by
      simp only [zeroExtend, hb, ↓reduceIte]
    have e3 : zeroExtend old (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) b =
        fun q => up b ⟨q, Finset.subset_univ _, hne q⟩ := funext fun x => by
      simp only [zeroExtend, hb, ↓reduceIte]
    have e4 : colWeight old W b = W := by simp only [colWeight, hb, ↓reduceIte]
    rw [e1, e2, e3, e4]
    exact colBounds_of_itemInvB hne h hb
  · constructor <;> simp [zeroExtend, colWeight, hb, env]

end QPS2K
