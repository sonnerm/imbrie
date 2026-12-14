import imbrie.QAEncoderProtectedBarrier
import imbrie.QAEncoderProtectedShift
import imbrie.QAEncoderProtectedPath
import imbrie.QALocalPrices
import imbrie.QAPairRows

/-! # Reduction of both local price estimates to local two-sample bounds -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}

def Criterion (C : QRPC.ConstRec) (P : DisorderLaw) : Prop :=
  let F := QXFinal3.F3g C P QUConst.qStar
  ∀ γ, F.InRange γ → ∀ L e n (r : QPRLK.RowKey''),
    (QPD4.rowBaseC'' F QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ x ∈ QCDom.DStar F QUConst.qStar.par1 γ L e n r, ∀ S : Finset (QPT1Price.coords e), QAPair.Together S →
    ∀ u : ℝ, 0 < u → SLPolar.dil S u x ∈ QCDom.DStar F QUConst.qStar.par1 γ L e n r →
      Comparison (shifted F QUConst.qStar.par1 γ L e n r x (SLPolar.dil S u x)) (Local.windows C P L e)
        (QPT1Price.jOf F.par e) (QPConstEx.epsOf γ) S (fun c => c.1.1) (fun c => |x c - SLPolar.dil S u x c|)

omit [QRPC.Adm Crec] in
theorem free_together
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {d : Fin L} (h : QAChoose.Free (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) r d) :
    QAPair.Together {QUT1Zero.kOf e d (QARadial.changed_pivot hr (Finset.mem_filter.mp h.1).2).1} := by
  intro _ a ha ha'
  rw [Finset.mem_singleton.mp ha] at ha'
  change ((d.val : ℤ) = CD.lo e) at ha'
  have hm : (d.val : ℤ) ∈ QPT1Def.resBox e := by
    have hd := (Finset.mem_filter.mp h.1).2
    obtain ⟨ω, _, j, _, _, _, _, _, i, _, _, _, _, _, u, v, _, _, _, hu, hv⟩ := hr
    by_contra hn
    apply hd
    rw [← hu, ← hv]
    simp only [QPRLT1.labL, QPT1Price.labSet, Finset.mem_filter, hn, false_and, ↓reduceIte]
  have hl := (Finset.mem_Icc.mp hm).1
  omega

theorem all_supported (Ψ : QPGauge.Phase (MBL.Config L)) (K : Finset (Fin L)) :
    MFI.SupportedOn (K ∪ Finset.univ) Ψ.U.val :=
  fun i hi => absurd (Finset.mem_union_right _ (Finset.mem_univ i)) hi

theorem costs_of_comparison (hs : QFTyIR3.StripNeedC Crec P) (hc : Criterion Crec P) :
    Local.Costs Crec P := by
  intro γ hγ L e n r hr _ _ _
  constructor
  · rintro ⟨d, h⟩
    refine ⟨d, h, ?_⟩
    intro x hx u hu hy
    obtain ⟨Ψ, hΨ⟩ := shifted_frames hs hγ hr hx hy
    have he := hc γ hγ L e n r hr x hx _ (free_together hr h) u hu hy
    refine free_path hs hγ hr hx hy ⟨Ψ, fun j _ hj => ?_⟩
    exact ⟨all_supported _ _, shifted_estimates he hj (hΨ _ hj)⟩
  · rintro ⟨k, τ, h⟩
    refine ⟨k, τ, h, ?_⟩
    intro x hx u hu hy
    obtain ⟨Ψ, hΨ⟩ := shifted_frames hs hγ hr hx hy
    have he := hc γ hγ L e n r hr x hx _ (QAPair.selected_together hs hγ hr hx h) u hu hy
    refine birth_path hs hγ hr hx hy ⟨Ψ, fun j hi hj => ?_⟩
    exact ⟨supported_frame hs hγ hr hx hy h (fun _ hn => (ite_eq_right hn).symm) hi hj (hΨ j hj),
      shifted_estimates he hj (hΨ j hj)⟩

end Prices
end QAProtected
