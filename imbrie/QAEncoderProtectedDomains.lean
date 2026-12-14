import imbrie.QAEncoderProtectedTrace
import imbrie.QASelectedSplit
import imbrie.QATestsWord

/-! # Later small assignments on the actual row have exterior ancestors -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "H₀" => QPRLT1.decH (Prod.fst (Prod.fst r))
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ} {i j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y

theorem grades_here (hγ : (F₀).InRange γ) : LaterGrades T₀ i := by
  let p := (F₀).Pr γ (QPRLT1.ofBox e x)
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hk (j : ℕ) : ((T₀).rA j).Y.st.k = j+1 := by
    change (QUO2aRun.runR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e x) (fun _ _ => false) x j).Y.st.k = _
    rw [QUO2aRun.runR_own]
    exact QUGCdPair.runLD_k (F := F₀) (r := r.1) (par' := p₀) (γ := γ) _ x j
  refine ⟨PX.SJ.withRq_valid (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) (QPRLT1.ofBox e x) 0 hL.valid,?_,?_⟩
  · intro j hj
    rw [hk]
    have he : p.ashell (j+1) = QPConstEx.ashT (j+1) := QPConstEx.PT_ashell ε₀ (j+1)
    exact (QPConstEx.aT_strictMono.monotone hj).trans ((floor_shell j).trans_eq he.symm)
  · intro j hj
    change ∀ u, QPConstEx.aT i ≤ ((QUO2aRun.runR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e x)
      (fun _ _ => false) x j).Y.st.ord.entry u).grade
    rw [QUO2aRun.runR_own]
    intro u
    have h := QATests.local_floor hL p₀ L e r.1 ((F₀).D L) x j u
    rw [QUGCdPair.runLD_k] at h
    exact (QPConstEx.aT_strictMono.monotone (Nat.le_succ_of_le hj)).trans h

theorem inside_here (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hj : j < J₀) : Inside T₀ j := by
  let p := (F₀).Pr γ (QPRLT1.ofBox e x)
  let Z := QARoster.active F₀ p₀ γ L e r.1 x j
  change ∀ τ : I1OpStep.TIx L (I1OpRun.birthsAt H₀ j), ∀ q, AsgPend p Z (I1OpStep.tC τ) q →
    Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L (I1OpStep.tB τ)
  unfold Z QARoster.active QCRem.zR
  rw [QUO2aRun.runR_own]
  exact ((QFEtAuditR6.locRun_dStar hs hγ hr x hx).clock j hj).G4

omit [QRPC.Adm Crec] in
theorem future_side (h : QAChoose.Selected J₀ r k τ) (hreg : Register H₀ (QPT1Price.Qiv e))
    (hj : k+1 ≤ j) (hJ : j < J₀) (ν : I1OpStep.TIx L (I1OpRun.birthsAt H₀ j)) :
    clip L (I1OpStep.tB ν) ⊆ leftSide L (I1OpStep.tB τ) k ∨
      clip L (I1OpStep.tB ν) ⊆ rightSide L (I1OpStep.tB τ) k := by
  have he : QALocalBirth.recOf k (QFEtM4.qOf r τ) ≠ QALocalBirth.recOf j (QFEtM4.qOf r ν) := by
    intro he
    have : k = j := congrArg PX.FH.BirthRec.k he
    omega
  have hg := gap_selected P h hreg (Nat.le_of_succ_le hj) hJ (List.get_mem _ ν.1) he
  change 10^16 * QPConstEx.aT (k+1) < (I1OpStep.tB τ).gap (I1OpStep.tB ν) at hg
  have hn : ¬ QPPiv9b.Near (500000 * (QPConstEx.aT (k+1) : ℤ)) (I1OpStep.tB τ) (I1OpStep.tB ν) := by
    intro hn
    have := QPPiv9b.gap_le_of_near hn (by positivity)
    omega
  rcases not_and_or.mp hn with hn|hn
  · left
    intro z hz
    have := mem_clip.mp hz
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by omega⟩
  · right
    intro z hz
    have := mem_clip.mp hz
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by omega⟩

end QAProtected
