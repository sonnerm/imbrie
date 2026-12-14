import imbrie.QAEncoderProtectedExterior
import imbrie.QAEncoderProtectedGrowth
import imbrie.QAEncoderProtectedGauge

/-! # The support constraint for the aligned provider after the protected clock -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "B₀" => I1WRun.boxS (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) 0 L (k+1) (I1VCompose.tS τ)
local notation "S₀" => QARadial.columns e B₀
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "R₀" => insideBuffer (L := L) (I1OpStep.tB τ) k

def barrier {L : ℕ} (T : QUNv.TwoRun L) (B : PP.Iv) (k j : ℕ) :=
  prior T (k+1) j ∪ expanded L B k (min j (k+1))

theorem barrier_next {T : QUNv.TwoRun L} {B : PP.Iv} : barrier T B k j ⊆ barrier T B k (j+1) := by
  apply Finset.union_subset_union
  · intro z hz
    obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_Ico.mpr ⟨h1,Nat.lt_succ_of_lt h2⟩,hz⟩
  · rcases lt_or_ge j (k+1) with hj|hj
    · rw [min_eq_left hj.le,min_eq_left hj]
      exact expanded_next _
    · rw [min_eq_right hj,min_eq_right (hj.trans j.le_succ)]

local notation "K₀" => barrier T₀ (I1OpStep.tB τ) k

theorem barrier_cell (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : QAChoose.Selected J₀ r k τ) (ho : ∀ c, c ∉ S₀ → x c = y c)
    (hj : j < J₀) (ν : I1OpStep.TIx L (QUP3.bsj r j)) :
    let b := (QUP3.bsj r j).get ν.1
    let R₁ := QPD7.Rj F₀ p₀ γ L e r y j
    let U := (I1OpStep.sPart L R₁).cell (I1OpStep.sCell R₁ (QUP3.bsj r j) ν)
    ¬ U ⊆ K₀ (j+1) → Disjoint U (K₀ j) ∧
      QUO2b.Kb F₀ p₀ γ L e r.1 j b x = QUO2b.Kb F₀ p₀ γ L e r.1 j b y := by
  intro b R₁ U
  have he : U = PX.RS.clip L (I1VCompose.tS ν) := (Local.region (y := y) hs hγ hr hy).cell j hj ν
  rw [he]
  intro hn
  rcases lt_or_ge j (k+1) with hlt | hge
  · have hc : ¬ PX.RS.clip L (I1VCompose.tS ν) ⊆ expanded L (I1OpStep.tB τ) k (j+1) := by
      intro hsub
      apply hn
      unfold barrier
      rw [min_eq_left hlt]
      exact hsub.trans Finset.subset_union_right
    have hr' := exact_guard hs hγ hr hx hy h ho hlt ν hc
    simp only [barrier, min_eq_left hlt.le, prior, Finset.Ico_eq_empty_of_le hlt.le,
      Finset.biUnion_empty, Finset.empty_union]
    exact hr'
  · exfalso
    apply hn
    rw [barrier,prior_next T₀ hge]
    intro z hz
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨ν,Finset.mem_univ _,hz⟩))

theorem supported_frame (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : QAChoose.Selected J₀ r k τ) (ho : ∀ c, c ∉ S₀ → x c = y c)
    (hi : k+1 ≤ j) (hj : j < J₀) {Ψ : QPGauge.Phase (MBL.Config L)}
    (ht : QPD7.GRelF Ψ (QUP3.runAy F₀ p₀ γ L e r y j) (QUP3.runGy F₀ p₀ γ L e n r x y (fun _ _ => false) j)) :
    MFI.SupportedOn (prior T₀ (k+1) j ∪ R₀) Ψ.U.val := by
  have hh := frame_run (K := K₀) rfl
    (fun m hm => QPD7.clockLoc_of_own F₀ p₀ γ L e r y _ x m
      (clock hs hγ hr hx hm) (clock hs hγ hr hy hm))
    (fun _ hm => gauges hs hγ hr hx hy hm)
    (fun _ _ => barrier_next) (fun _ hm => barrier_cell hs hγ hr hx hy h ho hm)
    hj ht
  rw [barrier,min_eq_right hi] at hh
  exact QPD8b.supp_mono hh (Finset.union_subset_union (Finset.Subset.refl _) (expanded_last _))

end Prices
end QAProtected
