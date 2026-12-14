import imbrie.QAGaugeInventory
import imbrie.QAGaugePositive

/-! # The per-site, per-grade estimate in an interior pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RP
namespace QAGauge.Track

variable {L : ℕ} {Y Z : GState L} {P : Params} {ω : Disorder} {X : State L}
  {V : Finset (Fin L)} {C D : ℝ} {p : ℕ} {x : ℤ}

structure SampleMass (X : State L) (C D : ℝ) : Prop where
  pos : ∀ x p, ∀ s : Finset X.aIdx,
    (∀ i ∈ s, (X.atom i).IsPos ∧ (anchor (X.atom i),(X.atom i).grade) = (x,p)) →
    ∑ i ∈ s, |(X.atom i).weight| ≤ C * D ^ p
  pend : ∀ (x : ℤ) (p : ℕ), ∀ s : Finset X.pend.idx,
    (∀ q ∈ s, (((X.pend.entry q).anchor.val : ℤ),(X.pend.entry q).grade) = (x,p)) →
    ∑ q ∈ s, |(X.pend.entry q).weight| ≤ C * D ^ p
  origin : ∀ i p y α I, (X.atom i).kind = .pos p y α I →
    1 ≤ p ∧ y ∈ I ∧ PKOutputs.IsInterval I ∧ I.card ≤ 183 * p
  grade : ∀ q, 1 ≤ (X.pend.entry q).grade

theorem sample_mass (h0 : J0 ω 0 X) (h2 : J2 X) (hH : GHist P ω 0 X)
    (h7 : J7 P X) (hph : P.Cph = 183) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : ∀ y p, X.Npos y p ≤ C * D ^ p) (hQ : ∀ y p, X.Nres y p ≤ C * D ^ p) :
    SampleMass X C D := by
  refine ⟨?_,?_,?_,fun q => (h0.pend q).2.1⟩
  · intro x p s h
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      obtain ⟨⟨r,y,α,I,hk⟩,he⟩ := h i hi
      simp only [anchor,Atom.grade,hk,Prod.mk.injEq] at he
      have ht : s ⊆ Finset.univ.filter (fun i => ∃ α I, (X.atom i).kind = .pos p y α I) := by
        intro j hj
        obtain ⟨⟨r',y',α',I',hk'⟩,he'⟩ := h j hj
        simp only [anchor,Atom.grade,hk',Prod.mk.injEq] at he'
        have hy : y' = y := Fin.ext (by exact_mod_cast he'.1.trans he.1.symm)
        rw [hy,he'.2] at hk'
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,α',I',hk'⟩
      refine le_trans ?_ ((PX.PW.hist_posReg_inline P ω 0 h0 hH y p).trans (hA y p))
      rw [Finset.sum_congr (s₁ := s) rfl (g := fun i => (X.atom i).weight)
        (fun i _ => abs_of_nonneg (WeakA.atom_weight_pos ω 0 h0 i).le)]
      exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => (WeakA.atom_weight_pos ω 0 h0 i).le)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs,Finset.sum_empty]
      positivity
  · intro x p s h
    by_cases hs : s.Nonempty
    · obtain ⟨q,hq⟩ := hs
      refine (pending_register h0 hH (X.pend.entry q).anchor p s ?_).trans (hQ _ _)
      intro r hr
      have he := Prod.mk.inj (h r hr)
      exact ⟨Fin.ext (by exact_mod_cast he.1.trans (Prod.mk.inj (h q hq)).1.symm),he.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs,Finset.sum_empty]
      positivity
  · intro i p y α I hk
    have h := h7 _ _ _ _ _ hk
    rw [hph] at h
    exact ⟨(h0.pos _ _ _ _ _ hk).1, (h2.pos _ _ _ _ _ hk).2.2.2.1, hH.posIval _ _ _ _ _ hk,
      by exact_mod_cast h⟩

theorem physical_sample_mass {F : QPRun.RuleFam} {γ C₀ θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C₀ θ0 β' K) (hu : AJGood.UnitBox ω)
    (L m : ℕ) (hph : (F.P γ).Cph = 183)
    (hD : 1 ≤ D) (hdD : ∀ j, (F.P γ).Dprev j ≤ D) :
    SampleMass (Physical F γ ω (L := L) m) (F.P γ).Cres (32 * D) := by
  let P := F.Pr γ ω
  let Y := (F.runAt γ ω L m).1
  let Z := gpassZ P Y
  have hG := (QPFacts.run_inv h hu L m).1
  have hV : P.Valid := PX.SJ.withRq_valid F.bp (F.P γ) ω 0 h.valid
  have hp := gpassZ_laws (L := L) P ω 0 θ0 K hV
    (PX.SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ)
    (PX.SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat) hu
  have hi := hp.inter Y hG
  have hJ := hp.j10 Y hG
  have hsame : ∀ j, P.Dprev j = (F.P γ).Dprev j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Params.Dprev,Params.Dprev,ih]; rfl
  have hdD' : P.Dprev (Z.st.k + 1) ≤ D := (hsame _).trans_le (hdD _)
  have hd := PX.Dprev_nonneg P (Z.st.k + 1)
  have hC : 2 ≤ P.Cres := hV.Cres
  refine sample_mass hi.j0 hi.j2 (hp.hist Y hG) hi.j7 hph
    ((by norm_num : (0 : ℝ) ≤ 2).trans hC) (by positivity) ?_ ?_
  · intro y p
    refine (hJ.Npos y p).trans ?_
    exact (pow_le_pow_left₀ hd (hdD'.trans (by linarith : D ≤ 32 * D)) _).trans
      (le_mul_of_one_le_left (by positivity) ((by norm_num : (1 : ℝ) ≤ 2).trans h.valid.Cres))
  intro y p
  refine (hJ.Nres y p).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (raw_pow_le hd hdD' hD le_rfl) (by linarith)

end QAGauge.Track
