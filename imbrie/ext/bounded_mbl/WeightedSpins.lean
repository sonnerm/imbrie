import imbrie.ext.bounded_mbl.BareElimination
import imbrie.ext.bounded_mbl.FrameProduct

/-! # Physical spin tails and conservation error in the weighted frame -/

open MBL Matrix NormedSpace MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

private theorem site_support (i : Fin L) (a : Fin 3) : MFI.SupportedOn (ball i 0) (siteOp i (pauli a)) := by
  intro k hk P
  apply Anderson.siteOp_commute _ P (pauli a)
  rintro rfl
  simp [ball] at hk

private theorem zero_ball (i : Fin L) : ball i 0={i} := by
  ext j
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Nat.add_zero,Finset.mem_singleton]
  exact ⟨fun h => Fin.ext (le_antisymm h.2 h.1),fun eq => by subst j; simp⟩

/-- The same exponential tail bound holds at every prefix for which the sum
of interval-generator strengths fits in the spatial weight budget. -/
theorem frameProduct_lbit_tail {κ : ℕ → Type} [∀ j,Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ)
    (a : ℕ → ℝ) (n : ℕ) {μ ν : ℝ} (hν : 0 < ν)
    (room : 2*(∑ j ∈ Finset.range n,a j)+ν ≤ μ)
    (ints : ∀ j < n,(A j).Intervals) (ha : ∀ j < n,0 ≤ a j)
    (bounds : ∀ j < n,(A j).Bounded μ (a j))
    (frame : ∀ j < n,(U j : Op L)=exp (A j).total)
    (skew : ∀ j < n,star (A j).total = -(A j).total) (i : Fin L) (s : Fin 3) (r : ℕ) :
    tail (frameProduct U n) i s r ≤ 2*Real.exp μ*Real.exp (-ν*r) := by
  have h := (frameProduct_expansion A U a n (Interaction.observableExpansion_ball i 0 (site_support i s) μ)
    ints ha bounds frame skew (by linarith only [room,hν])).weaken
    (show ν ≤ μ-2*(∑ j ∈ Finset.range n,a j) by linarith only [room])
  have t := Interaction.ObservableExpansion.lbit_tail (U := frameProduct U n) (s := s) h hν r
  rw [zero_ball,Finset.card_singleton,Nat.cast_one,mul_one] at t
  refine t.trans ?_
  calc
    _ ≤ 2*Real.exp (-ν*r)*(Real.exp μ*1) := by gcongr; exact Anderson.norm_siteOp_pauli_le i s
    _ = _ := by ring

/-- A common small interval generator gives the model's canonical
conditional-expectation tails at all sites, Pauli components and radii. -/
theorem lbit_tail_of_generator {ι : Type*} [Fintype ι] (A : Interaction L ι) (ia : A.Intervals)
    (U : unitaryGroup (Config L) ℂ) (frame : (U : Op L)=exp A.total) (skew : star A.total = -A.total)
    {μ ν a : ℝ} (hν : 0 < ν) (hm : ν < μ) (ha : 0 ≤ a) (hA : A.Bounded μ a)
    (small : 4*Real.exp 1*a/(μ-ν) < 1) (i : Fin L) (s : Fin 3) (r : ℕ) :
    tail U i s r ≤ (2*Real.exp μ/(1-4*Real.exp 1*a/(μ-ν)))*Real.exp (-ν*r) := by
  let G := Interaction.scaled (-1) A
  have eq : G.total= -A.total := by simp [G,Interaction.scaled_total]
  have strength : G.Bounded μ a := by
    intro j
    calc
      _ = Interaction.siteMass A μ j := by simp [G,Interaction.siteMass,Interaction.weight,Interaction.scaled]
      _ ≤ _ := hA j
  let X := siteOp i (pauli s)
  have y : exp G.total*X*exp (-G.total)=lbit U i s := by
    rw [eq,neg_neg,lbit,frame,star_exp,skew]
  obtain ⟨Z,supp,close,_⟩ := G.conjugation_window_local (Interaction.intervals_scaled ia _) i 0 r
    hν hm ha strength small 0 0 (fun _ => 0) 0 (by simp) X (site_support i s)
  rw [y,zero_ball,Finset.card_singleton,Nat.cast_one,mul_one] at close
  have fix := WeakLink.localize_eq_of_commute _ _ fun j hj P => (supp j hj P).symm
  have ct := WeakLink.norm_sub_localize_le (ball i r) (lbit U i s-Z)
  rw [Anderson.localize_sub,fix,show lbit U i s-Z-(localize (ball i r) (lbit U i s)-Z)
      = lbit U i s-localize (ball i r) (lbit U i s) by abel,norm_sub_rev (lbit U i s) Z] at ct
  have non : 0 ≤ Real.exp (-ν*r)*(Real.exp μ/(1-4*Real.exp 1*a/(μ-ν))) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (sub_pos.mpr small).le)
  have hx := mul_le_mul_of_nonneg_left (Anderson.norm_siteOp_pauli_le i s) non
  change ‖lbit U i s-localize (ball i r) (lbit U i s)‖ ≤ _
  change _ ≤ _*‖siteOp i (pauli s)‖ at close
  exact ct.trans ((mul_le_mul_of_nonneg_left (close.trans hx) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

/-- The retained terms away from the physical site commute with its bare Z.
The finite interval remainder is charged only through that site. -/
private theorem bare_lbit_commutator {J Δ g b : ℝ} {ω : Disorder} {o : ℕ}
    (U : unitaryGroup (Config L) ℂ) {ι : Type*} [Fintype ι] (R : Interaction L ι)
    (form : inEigenbasis U (boxHam J Δ ω o L) =
      boxHam 0 Δ ω o L+(retainedBare J Δ ω o L g).total+R.total)
    (hR : R.Bounded (1/4) b) (i : Fin L)
    (good : ∀ x, i ∈ ball x 1 → (retainedBare J Δ ω o L g).term x=0) :
    let H := boxHam J Δ ω o L
    ‖H*lbit U i 2-lbit U i 2*H‖ ≤ 2*b := by
  let K := retainedBare J Δ ω o L g
  let Z := siteOp i (pauli 2)
  have diag : Commute (boxHam 0 Δ ω o L) Z := commute_chainHam_zero .. 
  have ck : Commute K.total Z := by
    apply Commute.sum_left
    intro x _
    by_cases hit : i ∈ ball x 1
    · rw [show K.term x=0 from good x hit]; exact Commute.zero_left _
    · exact (K.supported x i hit (pauli 2)).symm
  have fixed : inEigenbasis U (lbit U i 2) = Z := (Unitary.conjStarAlgAut ℂ (Op L) U).apply_symm_apply _
  dsimp only
  rw [← norm_inEigenbasis U,inEigenbasis_sub,inEigenbasis_mul,inEigenbasis_mul,fixed,form,add_mul,mul_add,
    (diag.add_left ck).eq,add_sub_add_left_eq_sub]
  have bound := norm_commutator_sum_touching R.term R.region R.supported (site_support i 2)
  have count := Interaction.touching_norm (by norm_num : (0:ℝ) ≤ 1/4) hR (ball i 0)
  rw [zero_ball,Finset.card_singleton,Nat.cast_one,one_mul] at count
  rw [zero_ball] at bound
  refine bound.trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left count (by norm_num : (0:ℝ) ≤ 2))
    (Anderson.norm_siteOp_pauli_le i 2) (norm_nonneg _) (mul_nonneg (by norm_num) ((R.siteMass_nonneg (1/4) i).trans (hR i)))).trans_eq (mul_one _)

/-- At every physical length one frame has exponential tails on every sample.
LLA bounds the sitewise exception to its quadratic conservation estimate. -/
theorem LLA.weighted_bare_spins {J Δ ν C g : ℝ} (lla : LLA J Δ ν C) (hg : 0 < g)
    (small : (2*bareLieFactor+176)*(6*Real.exp 3*|J|) ≤ g) (o L : ℕ) :
    let b := 6*Real.exp 3*|J|
    ∃ U : Disorder → unitaryGroup (Config L) ℂ,
      (∀ ω i s r, tail (U ω) i s r ≤ 4*Real.exp 1*Real.exp (-(1/4:ℝ)*r)) ∧
      ∀ i, law {ω | 8*bareLieFactor*b^2/g <
        ‖boxHam J Δ ω o L*lbit (U ω) i 2-lbit (U ω) i 2*boxHam J Δ ω o L‖} ≤
        3*ENNReal.ofReal (g^ν*(1+|C|)^13) := by
  let b := 6*Real.exp 3*|J|
  let a := 144*Real.exp 8*b/g
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ratio : 4*Real.exp 1*a/(1-(1/4)) ≤ 1/2 := by
    have h := (div_le_iff₀ hg).mpr (show bareLieFactor*b ≤ (1/2)*g by
      change (2*bareLieFactor+176)*b ≤ g at small; linarith only [small,hb])
    have eq : bareLieFactor*b/g = 16*Real.exp 1*a := by dsimp [bareLieFactor,a]; ring
    rw [eq] at h
    norm_num at ⊢
    nlinarith only [h,mul_nonneg (Real.exp_pos 1).le ha]
  choose A U R fr skew ints ab form _ rb using fun ω => physical_bare_elimination J Δ ω o L hg small
  refine ⟨U,?_,?_⟩
  · intro ω i s r
    have t := lbit_tail_of_generator (A ω) (ints ω) (U ω) (fr ω) (skew ω)
      (ν := 1/4) (by norm_num) (by norm_num) ha (ab ω) (by linarith only [ratio]) i s r
    refine t.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    apply (div_le_iff₀ (show 0 < 1-4*Real.exp 1*a/(1-1/4) by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ratio (Real.exp_pos 1).le]
  · intro i
    refine (measure_mono (t := {ω | ∃ x, i ∈ ball x 1 ∧ (retainedBare J Δ ω o L g).term x ≠ 0}) ?_).trans
      (lla.law_retained_bare hg o L i)
    intro ω bad
    by_contra! none
    have h := bare_lbit_commutator (U ω) (R ω) (form ω) (rb ω) i (by simpa using none)
    change 8*bareLieFactor*b^2/g < _ at bad
    change _ ≤ 2*(4*bareLieFactor*b^2/g) at h
    exact (not_lt_of_ge (h.trans_eq (by ring))) bad

/-- The exception probability fixes one positive hopping interval and one
quadratic conservation constant for every volume and site. -/
theorem weighted_spins_of_lla (ν C ε : ℝ) (hν : 0 < ν) (hε : 0 < ε) :
    ∃ J₀ K : ℝ, 0 < J₀ ∧ 0 < K ∧ ∀ J Δ : ℝ, |J| ≤ J₀ → LLA J Δ ν C →
      ∀ o L, ∃ U : Disorder → unitaryGroup (Config L) ℂ,
        (∀ ω i s r, tail (U ω) i s r ≤ 4*Real.exp 1*Real.exp (-(1/4:ℝ)*r)) ∧
        ∀ i, law {ω | K*|J|^2 <
          ‖boxHam J Δ ω o L*lbit (U ω) i 2-lbit (U ω) i 2*boxHam J Δ ω o L‖} ≤
            ENNReal.ofReal ε := by
  let P := (1+|C|)^13
  let g := (ε/(3*P))^(1/ν)
  have hP : 0 < P := by dsimp [P]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hK : 0 < bareLieFactor := by unfold bareLieFactor; positivity
  let z := (2*bareLieFactor+176)*(6*Real.exp 3)
  have hz : 0 < z := by dsimp [z]; positivity
  refine ⟨g/z,8*bareLieFactor*(6*Real.exp 3)^2/g,by positivity,by positivity,?_⟩
  intro J Δ hJ lla o L
  have small : (2*bareLieFactor+176)*(6*Real.exp 3*|J|) ≤ g := by
    have e := (le_div_iff₀ hz).mp hJ
    dsimp [z] at e
    linarith only [e]
  obtain ⟨U,tailU,prob⟩ := lla.weighted_bare_spins hg small o L
  refine ⟨U,tailU,fun i => ?_⟩
  rw [show 8*bareLieFactor*(6*Real.exp 3)^2/g*|J|^2 =
    8*bareLieFactor*(6*Real.exp 3*|J|)^2/g by ring]
  apply (prob i).trans
  have budget : 3*(g^ν*P)=ε := by
    dsimp only [g]
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hν.ne',Real.rpow_one]
    field_simp
  change 3*ENNReal.ofReal (g^ν*P) ≤ _
  rw [← budget,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  simp

end BoundedMBL
