import imbrie.QAEncoderFlat
import imbrie.QAEncoderIntervals
import imbrie.QR3PRotWin

/-! # The birth runs meeting a packed booking

The mask lies in the current booking and in the new cells of the
rotation's clock. A whole run charge therefore needs only the new
cell runs that meet this booking.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX

namespace QAEncoder.Flat
variable {L : ℕ} {V : Op L} {S : Finset (Fin L)} {z z' : Config L} {b : QPBXT.LEx L}

theorem original_turn : ∀ (a : QPBXTC.CLEx L) (p : Launch.Path),
    QPBXEncG.atP (slim a).toL p = some (.un (.conj V) S z z' b) →
    ∃ c, QPBXEncG.atP a.toL p = some (.un (.conj V) S z z' c)
  | .opq _, p, h => ⟨b,h⟩
  | .un k A u v a, p, h => by
    rcases cases_node k A u v a with he | ⟨_,_,_,he⟩
    · rw [he,QPBXTC.CLEx.toL] at h
      cases p with
      | nil => rw [QPBXEncG.atP_nil] at h; cases h; exact ⟨_,QPBXEncG.atP_nil _⟩
      | cons i p =>
        cases i with
        | zero => exact original_turn a p h
        | succ i => cases h
    · rw [he] at h; cases p <;> cases h
  | .word _ _ _ _ a _ _ _ _ _, 0 :: p, h
  | .shell _ _ _ _ _ _ a _ _ _ _ _ _, 0 :: 0 :: p, h => original_turn a p h
  | .word _ _ _ _ _ m _ _ _ as, (i+1) :: p, h
  | .shell _ _ _ _ _ _ _ m _ _ _ _ as, (i+1) :: p, h => by
    simp only [slim,QPBXTC.CLEx.toL,QPBXEncG.atP] at h ⊢
    split at h
    · rename_i hi
      rw [dite_eq_left hi]
      exact original_turn (as ⟨i,hi⟩) p h
    · cases h
  | .word .., [], h | .shell .., [], h | .shell .., [0], h
  | .shell .., 0 :: (_+1) :: _, h => by cases h

def zones (clk : QPCodex.CellRule.Clocks) (N : ℕ → Finset (Fin L))
    (C : QPCodex.CellRule.Cells L) : QPCodex.CellRule.Cells L :=
  fun p => QPBXEncFChk.runsMeet (((clk p).map N).getD ∅) (C p)

theorem zones_at {clk : QPCodex.CellRule.Clocks} {p : Launch.Path} {s : ℕ}
    {C : QPCodex.CellRule.Cells L} {N : ℕ → Finset (Fin L)}
    (h : clk p = some s) : zones clk N C p = QPBXEncFChk.runsMeet (N s) (C p) := by
  simp only [zones, h, Option.map_some, Option.getD_some]

theorem meet_image {B D : Finset (Fin L)} :
    QPBXT.img B ∩ QPBXT.img D ⊆ QPBXT.img (B ∩ D) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hz).1
  obtain ⟨y,hy,he⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hz).2
  have hh : y = x := Fin.ext (by exact_mod_cast he)
  subst y
  exact QPBXBitsGeo.mem_img'.mpr ⟨x,mem_inter.mpr ⟨hx,hy⟩,rfl⟩

theorem touches {N B : Finset (Fin L)} {D : Finset ℤ}
    (hn : D ⊆ QPBXT.img N) (hb : D ⊆ QPBXT.img B) :
    D ⊆ QPBXT.img (QPBXEncFChk.runsMeet N B) :=
  (subset_inter hb hn).trans (meet_image.trans (QR3P.rw3_img_mono (QPBXEncFChk.inter_sub_runsMeet N B)))

theorem in_zone {N B : Finset (Fin L)} {U R : Finset ℤ} (hV : QPBXEncF.ndS V ⊆ QPBXT.img N) :
    QPCodex.CellRule.mask V B U R ⊆ QPBXT.img (QPBXEncFChk.runsMeet N B) :=
  touches (inter_subset_left.trans (inter_subset_right.trans hV))
    (inter_subset_right.trans (QR3P.rw3_img_mono (filter_subset _ _)))

structure Position (clk : QPCodex.CellRule.Clocks) (N : ℕ → Finset (Fin L))
    (p : Launch.Path) (V : Op L) (j : ℕ) : Prop where
  born : ∃ s < j, clk p = some s ∧ QPBXEncF.ndS V ⊆ QPBXT.img (N s)

theorem position {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {i : (QPT2Cover.St F γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx}
    {cut : QPBXM.Note L → Bool} {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTC.texShellAtC F γ ω L j i t))
    {p : Launch.Path}
    (hp : QPBXEncG.atP (slim τ).toL p = some (.un (.conj V) S z z' b)) :
    Position (QPCodex.CellRule.physicalClock F γ L ω j i t cut) (QPBXEncF.newCells F γ ω L) p V j := by
  obtain ⟨_,ho⟩ := original_turn _ _ hp
  obtain ⟨s,hs,hc,rfl,_⟩ := QPCodex.CellRule.rotation_at_position F γ L ω j i t cut hτ _ ho
  exact ⟨s,hs,hc,QPBXEncFNest.ndS_Tall_run F γ ω L s⟩

end QAEncoder.Flat
