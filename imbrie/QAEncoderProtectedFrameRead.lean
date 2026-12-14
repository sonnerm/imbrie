import imbrie.QAGaugeWindowDiagonal
import imbrie.QALocalPinch
import imbrie.QPGaugeAlg
import imbrie.QPGaugeRun
import imbrie.QPGaugeStrong

/-! # Factorized changes of phase preserve the physical booking data -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPGauge

namespace QAProtected


namespace Prices
open Finset

variable {L d : ℕ} {Y Z : GState L} {Ψ : Phase (Config L)}

/-- The cell proof in QPD7.cj_supp_of_factorised extends to any union of cells. -/
theorem booked_support {old : PX.Partition L} (hf : Factorised old Ψ) (B₀ : Finset (Fin old.n))
    {K : Op L} (hK : MFI.SupportedOn (old.phys B₀) K) :
    MFI.SupportedOn (old.phys B₀) (cj Ψ.U K) := by
  obtain ⟨f, hfr, hfn, hfp⟩ := hf
  let inC : Fin old.n → Prop := fun c => old.cell c ⊆ old.phys B₀
  have hdisj : ∀ c, ¬ inC c → Disjoint (old.cell c) (old.phys B₀) :=
    fun _ hc => I1MPass.disj_cell_phys old (fun h => hc (old.cell_subset_phys h))
  let A : Phase (Config L) := ⟨fun x => ∏ c0 ∈ univ.filter inC, f c0 x, fun x => by
    rw [norm_prod]; exact Finset.prod_eq_one fun c0 _ => hfn c0 x⟩
  let B : Phase (Config L) := ⟨fun x => ∏ c0 ∈ univ.filter (fun c0 => ¬ inC c0), f c0 x, fun x => by
    rw [norm_prod]; exact Finset.prod_eq_one fun c0 _ => hfn c0 x⟩
  have hAB : Ψ.U.val = A.U.val * B.U.val := by
    rw [← Phase.mul_U]
    congr 2
    apply Phase.ext'
    funext x
    show Ψ.φ x = (∏ c0 ∈ univ.filter inC, f c0 x) * ∏ c0 ∈ univ.filter (fun c0 => ¬ inC c0), f c0 x
    rw [hfp x]
    exact (Finset.prod_filter_mul_prod_filter_not univ inC (fun c0 => f c0 x)).symm
  have hA : MFI.SupportedOn (old.phys B₀) A.U.val := diag_supp _ _ fun x y h => by
    show (∏ c0 ∈ univ.filter inC, f c0 x) = ∏ c0 ∈ univ.filter inC, f c0 y
    exact Finset.prod_congr rfl fun c0 hc0 => hfr c0 x y fun i hi =>
      h i ((show old.cell c0 ⊆ old.phys B₀ from (Finset.mem_filter.1 hc0).2) hi)
  have hB : MFI.SupportedOn (old.phys B₀)ᶜ B.U.val := diag_supp _ _ fun x y h => by
    show (∏ c0 ∈ univ.filter (fun c0 => ¬ inC c0), f c0 x) =
      ∏ c0 ∈ univ.filter (fun c0 => ¬ inC c0), f c0 y
    exact Finset.prod_congr rfl fun c0 hc0 => hfr c0 x y fun i hi => h i (Finset.mem_compl.2 fun hic =>
      Finset.disjoint_left.1 (hdisj c0 (Finset.mem_filter.1 hc0).2) hi hic)
  have hBK : Commute B.U.val K := QPCI.Sc.commute_disj hB hK disjoint_compl_left
  have hBB : B.U.val * star B.U.val = 1 := Unitary.mul_star_self_of_mem B.U.2
  have e : cj Ψ.U K = A.U.val * K * star A.U.val := by
    unfold cj
    rw [hAB, star_mul]
    calc A.U.val * B.U.val * K * (star B.U.val * star A.U.val)
        = A.U.val * (B.U.val * K) * star B.U.val * star A.U.val := by simp only [Matrix.mul_assoc]
      _ = A.U.val * (K * B.U.val) * star B.U.val * star A.U.val := by rw [hBK.eq]
      _ = A.U.val * K * (B.U.val * star B.U.val) * star A.U.val := by simp only [Matrix.mul_assoc]
      _ = A.U.val * K * star A.U.val := by rw [hBB, Matrix.mul_one]
  rw [e]
  exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' hA hK)
    (IntervalAverage.SupportedOn.star' hA)


theorem cj_commute {a b : Op L} (h : Commute a b) :
    Commute (cj Ψ.U a) (cj Ψ.U b) := by
  show cj Ψ.U a * cj Ψ.U b = _
  rw [← cj_mul,← cj_mul,h.eq]

structure Access (Y : GState L) (d : ℕ) : Prop where
  ord : ∀ i, MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op
  pend : ∀ q, MFI.SupportedOn (Y.st.part.phys (Y.st.pend.entry q).base) (Y.st.pend.entry q).op
  atom : ∀ i, MFI.SupportedOn (Y.st.part.phys (Y.st.atom i).book) (Y.st.atom i).op
  dg : I1VFrame.FC Y.st
  buf : QUZ.J5Z Finset.univ Y.st
  tight : QAGauge.Tight Y
  one : ∀ i, (Y.st.atom i).IsTable → ∃ c, (Y.st.atom i).book = {c}
  diam : QLPass.AllDiam d Y

theorem Access.shift (h : Access Y d) (hf : Factorised Y.st.part Ψ)
    (he : QUP3.PRel Ψ Y Z) : Access Z d := by
  obtain ⟨gs,U,rfl,-⟩ := he
  refine ⟨fun i => booked_support hf _ (h.ord i),fun q => booked_support hf _ (h.pend q),
    fun i => booked_support hf _ (h.atom i),?_,?_,h.tight,h.one,h.diam⟩
  · intro i
    change (cj Ψ.U (Y.st.atom i).op).IsDiag
    rw [cj_of_isDiag _ (h.dg i)]
    exact h.dg i
  · exact ⟨fun a s i ha hi hn => cj_commute (Ψ := Ψ) (h.buf.ord a s i ha hi hn),
      fun a s q ha hq hn => cj_commute (Ψ := Ψ) (h.buf.pend a s q ha hq hn)⟩


theorem Access.zone (h : Access Y d) (K : Finset (Fin L)) : QUSv.ZInv K Y.st :=
  ⟨fun i => (h.ord i).mono subset_union_left,fun i _ => h.ord i,
    fun i => (h.pend i).mono subset_union_left,fun i _ => h.pend i,
    fun i => (h.atom i).mono subset_union_left,fun i _ => h.atom i⟩

theorem Access.read (h : Access Y d) (hh : I1WHerm.HermSt Y.st) (hb : I1RPShell.Book Y)
    (i : Y.st.ord.idx) : QAGauge.LocalRead Y i :=
  QAGauge.localRead_zc (h.zone univ) (fun a _ => h.dg a) h.buf h.one h.tight hh hb
    (subset_univ _) (fun _ _ => subset_univ _)

theorem shift_pinched {a g : I1WRun.WSt L} {par : I1FRun.Params} {P : Params} {V : Finset (Fin L)}
    (h : QUP3.GRel Ψ a g) (hp : Local.Pinched par P a V) : Local.Pinched par P g V := by
  obtain ⟨⟨gs,U,hY,hS⟩,hF,hgt⟩ := h
  obtain ⟨Y,F,gt⟩ := g
  simp only at hY hF hgt
  subst Y F gt
  intro i hi
  let M := (a.Y.st.ord.entry i).op
  change I1WTRun.splitT par (QUP3.cjG Ψ a.Y gs U).st a.F a.gt (cj Ψ.U M) = PX.pinch (cj Ψ.U M)
  have ht := QUP3.splitT_m Ψ (m := cj Ψ.U) (fun _ => rfl) a.Y gs U par a.F a.gt hS M
  have hg : I1WTRun.splitT par a.Y.st a.F a.gt M = PX.pinch M := hp i hi
  exact ht.trans (by rw [hg,pinch_cj,cj_of_isDiag _ (PX.WeakB.pinch_isDiag _)])

end Prices
end QAProtected
