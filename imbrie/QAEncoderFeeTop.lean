import imbrie.QAEncoderBilling
import imbrie.QAEncoderPadded
import imbrie.QAEncoderPayers
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun

/-! # From local payments to the fixed window charge -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX QPT2Cover QPBXT QPBXTC QPBXEncF

namespace QAEncoder.Fees
variable {L : ℕ} (f : Frame L) (W : Finset (Fin L)) (D : Bill)

def events : Launch.Events (Ticket ⊕ ℕ) where
  source := D.disjSum (range f.j)
  region := Sum.elim Prod.snd (fun s => Padded.band s (f.N s) W)
  before p := Sum.elim (fun d => ¬ p <+: d.1) (Age.Before f.τ p)

theorem fee : (events f W D).price =
    price D + ∑ s ∈ range f.j, (Padded.band s (f.N s) W).card := by
  unfold Launch.Events.price events
  dsimp only
  rw [sum_disjSum]
  rfl

theorem cover (hW : usubF f.τ.toL = img W) {k : ℕ} (h : Proof f D k [] f.τ) :
    (events f W D).Controls f.cells f.g f.X f.τ := by
  intro p _ q hq r hp hle hn x hx b hb hc z hz
  have hq' : q ∈ Launch.addresses b r := Launch.below_address f.τ [] r hb hq hle hn
  have hh := h.2 r b hb q hq' x z ⟨hx,hz⟩ hc
  constructor
  · rintro (d | s) _ he
    · exact fun h' => he ((hp.trans hle).trans h')
    · exact Age.Before.down he (hp.trans hle)
  rcases hh with ⟨B,hB,hz⟩ | ⟨s,hs,hh,hx',he,hd⟩
  · refine ⟨.inl (r,B),inl_mem_disjSum.mpr hB,hz,?_,fun hn => hn hp⟩
    exact fun hh => hn (hle.eq_of_length (Nat.le_antisymm hle.length_le (List.IsPrefix.length_le hh)))
  · have hsub : Launch.jumpSites f.τ.toL f.cells f.g q ⊆ img W := by
      rw [← hW]
      unfold Launch.jumpSites
      cases he : QPBXEncG.atP f.τ.toL q with
      | none => exact empty_subset _
      | some a => exact inter_subset_right.trans (Launch.tracked _ _ he)
    have hW' : x ∈ W := by
      obtain ⟨y,hy,hyx⟩ := QPBXBitsGeo.mem_img'.mp (hsub hx)
      exact (show y = x from Fin.ext (by exact_mod_cast hyx)) ▸ hy
    have hun : PKOutputs.IsInterval (univ : Finset (Fin L)) := fun _ _ _ _ _ _ _ => mem_univ _
    rw [Launch.jump_hull] at hz
    obtain ⟨y,_,rfl⟩ := QPBXBitsGeo.mem_img'.mp
      (Launch.hull_inside hun (hsub.trans (QPBXBitsInv.img_mono (subset_univ W))) hz)
    refine ⟨.inr s,inr_mem_disjSum.mpr (mem_range.mpr hs),?_,he,hh.excludes hp⟩
    refine Padded.band_mem hx' hW' ?_ ?_ <;> unfold near Radius.limit at hd <;> unfold Padded.wide <;> omega

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

theorem fixed_certificate (hγ : (F).InRange γ) {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (texShellAtC F γ ω L j i t))
    (cells : QPCodex.CellRule.Cells L) {u v : Config L} {g : Gd} (h : Thread.Witness τ false ∅ g u v)
    {m : ℕ} (hc : Certificate ⟨τ,St F γ ω L j,newCells F γ ω L,j,cells,g⟩ j [] τ m) :
    Trace.fixedWindow cells (usubF τ.toL) g τ.toL [] ≤
      9045 * grade F γ ω L j i + 4 * m := by
  obtain ⟨D,hp,hd⟩ := hc
  let f : Frame L := ⟨τ,St F γ ω L j,newCells F γ ω L,j,cells,g⟩
  let W := QPLiveM.rootS (texShellAtC F γ ω L j i t)
  have hu : usubF τ.toL = img W :=
    QPCodex.tracked_eq_rootWindow (QXFinal.legal_X P.densityBound hγ) hf.1 j i t _ hτ
  have hs := Padded.total hγ j i t hf
  have he := (events f W D).fixed_controls hγ hf hτ cells h (cover f W D hu hp)
  rw [fee] at he
  dsimp only [f,W] at he
  omega

end QAEncoder.Fees
