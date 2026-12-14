import imbrie.ext.bounded_mbl.TransitionGap
import imbrie.ext.bounded_mbl.DressedWindow

/-! # Local dressed energy gaps from physical interval gaps -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Only remainder terms meeting the transition window can contribute. -/
theorem norm_commutator_sum_touching {κ : Type*} [Fintype κ] (R : κ → Op L) (T : κ → Finset (Fin L))
    (hs : ∀ k, MFI.SupportedOn (T k) (R k)) {A : Finset (Fin L)} {X : Op L}
    (hx : MFI.SupportedOn A X) :
    ‖(∑ k, R k)*X-X*(∑ k, R k)‖ ≤
      (2*∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (T k) A), ‖R k‖)*‖X‖ := by
  let C (k : κ) := R k*X-X*R k
  let I := Finset.univ.filter (fun k => ¬ Disjoint (T k) A)
  have off (k : κ) (_ : k ∈ Finset.univ) (hk : k ∉ I) : C k = 0 := by
    have dis : Disjoint (T k) A := by simpa [I] using hk
    exact sub_eq_zero.mpr (commute_supported_disjoint (hs k) hx dis).eq
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  change ‖∑ k, C k‖ ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ I) off]
  calc
    _ ≤ ∑ k ∈ I, ‖C k‖ := norm_sum_le ..
    _ ≤ ∑ k ∈ I, 2*‖R k‖*‖X‖ := by
      apply Finset.sum_le_sum
      intro k _
      exact (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by ring))
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum]

/-- Transfer a physical gap through a dressing with both spectator variation and
a tail on the pulled-back transition. The cut need not preserve its square. -/
theorem BoxSep.dressed_transition_gap_tail {κ : Type*} [Fintype κ] {J Δ g : ℝ} {ω : Disorder} {o p : ℕ} (i : Fin L)
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    (U : unitaryGroup (Config L) ℂ) {e : Config L → ℝ} {F A : Finset (Fin L)}
    (sub : F ⊆ A) {η : ℝ} (hη : 0 ≤ η)
    (localE : ∀ s t, (∀ j ∉ F, s j = t j) → ∀ z : Config L,
      |(e s-e t)-(e (splice A s z)-e (splice A t z))| ≤ η)
    {ε k : ℝ} (he : 0 ≤ ε)
    (pull : ∀ X, MFI.SupportedOn A X → X*X=0 →
      let Y := (Unitary.conjStarAlgAut ℂ (Op L) U).symm X
      let H := boxHam J Δ ω o L
      ∃ Z, MFI.SupportedOn (ball i p) Z ∧ ‖Z-Y‖ ≤ ε*‖Y‖ ∧ ‖H*(Z-Y)-(Z-Y)*H‖ ≤ k*‖Y‖)
    {R : κ → Op L} (T : κ → Finset (Fin L)) (hs : ∀ k, MFI.SupportedOn (T k) (R k))
    (form : inEigenbasis U (boxHam J Δ ω o L) = diagonal (fun s => (e s : ℂ)) + ∑ k, R k)
    {s t : Config L} (hne : s ≠ t) (outside : ∀ j ∉ F, s j = t j) :
    (g*(1-ε-Real.sqrt (ε*(2+ε)))-4*k)/4-η-2*∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (T k) A), ‖R k‖ ≤ |e s-e t| := by
  obtain ⟨X,hx,hz,hn,entries⟩ := exists_window_transition A hne fun j hj => outside j (fun hf => hj (sub hf))
  let D := diagonal (fun u => (e u : ℂ))
  let freq u := e (splice A s u)-e (splice A t u)
  have trans : D*X-X*D = diagonal (fun u => (freq u : ℂ))*X := by
    ext u v
    simp only [D,Matrix.sub_apply,diagonal_mul,mul_diagonal]
    by_cases h : X u v = 0
    · simp [h]
    obtain ⟨hu,hv,ho⟩ := entries u v h
    have lu : splice A s u = u := by funext j; by_cases hj : j ∈ A <;> simp [splice,hj,hu]
    have lv : splice A t u = v := by funext j; by_cases hj : j ∈ A <;> simp [splice,hj,hv,ho]
    simp only [freq,lu,lv,Complex.ofReal_sub]
    ring
  have freqBound : ‖diagonal (fun u => (freq u : ℂ))‖ ≤ |e s-e t|+η := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro u
    simp only [Complex.norm_real,Real.norm_eq_abs]
    have tri := abs_sub_le (freq u) (e s-e t) 0
    rw [sub_zero,sub_zero,abs_sub_comm (freq u)] at tri
    have close := localE s t outside u
    change |(e s-e t)-freq u| ≤ η at close
    linarith
  let f := Unitary.conjStarAlgAut ℂ (Op L) U
  let Y := f.symm X
  have hy : Y*Y=0 := by change f.symm X * f.symm X = 0; rw [← map_mul,hz,map_zero]
  have eqY : inEigenbasis U Y = X := f.apply_symm_apply _
  obtain ⟨Z,supp,tail,commTail⟩ := pull X hx hz
  let G := g*(1-ε-Real.sqrt (ε*(2+ε)))-4*k
  have gap := box.ball_transition_tail i hg hy supp he tail commTail
  change G*‖Y‖ ≤ 4*‖boxHam J Δ ω o L*Y-Y*boxHam J Δ ω o L‖ at gap
  rw [← norm_inEigenbasis U Y,eqY,← norm_inEigenbasis U (_-_),inEigenbasis_sub,
    inEigenbasis_mul,inEigenbasis_mul,eqY,form,add_mul,mul_add] at gap
  let K := ∑ k, R k
  change G*‖X‖ ≤ 4*‖D*X+K*X-(X*D+X*K)‖ at gap
  rw [show D*X+K*X-(X*D+X*K) = (D*X-X*D)+(K*X-X*K) by abel,trans] at gap
  have tri := norm_add_le (diagonal (fun u => (freq u : ℂ))*X) (K*X-X*K)
  have left := (norm_mul_le (diagonal (fun u => (freq u : ℂ))) X).trans
    (mul_le_mul_of_nonneg_right freqBound (norm_nonneg X))
  have h := gap.trans (mul_le_mul_of_nonneg_left
    (tri.trans (add_le_add left (norm_commutator_sum_touching R T hs hx))) (by norm_num))
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hn)).mp
  change (G/4-η-2*_)*‖X‖ ≤ _
  linarith only [h]

/-- Exterior spectator changes of size `η` subtract `η` from the
physical-box estimate for the dressed gap. The physical test only needs the
pulled-back transition on the chosen finite window. -/
theorem BoxSep.dressed_transition_gap_approx {κ : Type*} [Fintype κ] {J Δ g : ℝ} {ω : Disorder} {o p : ℕ} (i : Fin L)
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    (U : unitaryGroup (Config L) ℂ) {e : Config L → ℝ} {F A : Finset (Fin L)}
    (sub : F ⊆ A) {η : ℝ} (hη : 0 ≤ η)
    (localE : ∀ s t, (∀ j ∉ F, s j = t j) → ∀ z : Config L,
      |(e s-e t)-(e (splice A s z)-e (splice A t z))| ≤ η)
    (pull : ∀ X, MFI.SupportedOn A X →
      MFI.SupportedOn (ball i p) ((Unitary.conjStarAlgAut ℂ (Op L) U).symm X))
    {R : κ → Op L} (T : κ → Finset (Fin L)) (hs : ∀ k, MFI.SupportedOn (T k) (R k))
    (form : inEigenbasis U (boxHam J Δ ω o L) = diagonal (fun s => (e s : ℂ)) + ∑ k, R k)
    {s t : Config L} (hne : s ≠ t) (outside : ∀ j ∉ F, s j = t j) :
    g/4-η-2*∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (T k) A), ‖R k‖ ≤ |e s-e t| := by
  simpa using box.dressed_transition_gap_tail i hg U sub hη localE (ε := 0) (k := 0) le_rfl
    (fun X hx _ => ⟨_,pull X hx,by simp,by simp⟩) T hs form hne outside

/-- In one fixed dressing, a physical interval gap controls every local
transition energy. The only loss after the factor four is the sum of norms
of dressed remainder terms touching the window. -/
theorem BoxSep.dressed_transition_gap {κ : Type*} [Fintype κ] {J Δ g : ℝ} {ω : Disorder} {o p : ℕ} (i : Fin L)
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    (U : unitaryGroup (Config L) ℂ) {e : Config L → ℝ} {F A : Finset (Fin L)}
    (sub : F ⊆ A) (localE : LocalEnergyDifferences e F A)
    (pull : ∀ X, MFI.SupportedOn A X →
      MFI.SupportedOn (ball i p) ((Unitary.conjStarAlgAut ℂ (Op L) U).symm X))
    {R : κ → Op L} (T : κ → Finset (Fin L)) (hs : ∀ k, MFI.SupportedOn (T k) (R k))
    (form : inEigenbasis U (boxHam J Δ ω o L) = diagonal (fun s => (e s : ℂ)) + ∑ k, R k)
    {s t : Config L} (hne : s ≠ t) (outside : ∀ j ∉ F, s j = t j) :
    g/4-2*∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (T k) A), ‖R k‖ ≤ |e s-e t| := by
  simpa only [sub_zero] using box.dressed_transition_gap_approx i hg U sub (η := 0) le_rfl
    (fun u v out z => by rw [localE u v out z,sub_self,abs_zero]) pull T hs form hne outside

/-- A controlled gate in a diagonal background with local transition energies
installs a shift supported in the same spectator window. -/
theorem LocalEnergyDifferences.shift_support {e : Config L → ℝ} {F W : Finset (Fin L)}
    (loc : LocalEnergyDifferences e F W) {S : unitaryGroup (Config L) ℂ}
    (ctrl : ControlledOn F W (S : Op L)) {R : Op L} (hs : MFI.SupportedOn W R) :
    let A := diagonal (fun s => (e s : ℂ))
    MFI.SupportedOn W (inEigenbasis S (A+R)-A) := by
  let d (s : Config L) := (e (splice W s 0) : ℂ)
  let t (s : Config L) := (e s : ℂ)-d s
  have small : MFI.SupportedOn W (diagonal d) := by
    intro k hk P
    ext s v
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases he : ∀ j, j ≠ k → s j = v j
    · have eq : splice W s 0 = splice W v 0 := by
        funext j
        by_cases hj : j ∈ W
        · simp [splice,hj,he j (fun h => hk (h ▸ hj))]
        · simp [splice,hj]
      rw [show d s = d v from congrArg (fun x => (e x : ℂ)) eq,mul_comm]
    · simp [siteOp,he]
  have fixed : Commute (S : Op L) (diagonal t) := by
    ext s v
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases he : ∀ j ∉ F, s j = v j
    · have diff := loc s v he 0
      have eq : t s = t v := by
        dsimp [t,d]
        exact_mod_cast (show e s-e (splice W s 0) = e v-e (splice W v 0) by linarith)
      rw [eq,mul_comm]
    · push Not at he
      rw [ctrl.flips _ _ he,zero_mul,mul_zero]
  have split : diagonal (fun s => (e s : ℂ)) = diagonal d + diagonal t := by
    rw [diagonal_add]
    congr 1; funext s; change _ = _ + (_-_); ring
  dsimp only
  rw [split,show diagonal d+diagonal t+R = (diagonal d+R)+diagonal t by abel]
  have eq : inEigenbasis S ((diagonal d+R)+diagonal t) = inEigenbasis S (diagonal d+R)+diagonal t := by
    rw [inEigenbasis,mul_add,add_mul,fixed.eq,Matrix.mul_assoc (diagonal t),
      show (S : Op L)*star (S : Op L)=1 from Unitary.coe_mul_star_self S,mul_one]
    rfl
  rw [eq,add_sub_add_right_eq_sub]
  have sup : MFI.SupportedOn W (diagonal d+R) := fun k hk P => (small k hk P).add_right (hs k hk P)
  have rot := supported_conjugate ctrl.support sup (Or.inl (Finset.Subset.refl _))
  exact fun k hk P => (rot k hk P).sub_right (small k hk P)

/-- The clipped ball is itself a physical block, so a frozen-window gap
on a ball yields a gate on exactly that ball. -/
theorem LocalEnergyDifferences.rotate_ball {e : Config L → ℝ} (i : Fin L) (w : ℕ)
    {F : Finset (Fin L)} (sub : F ⊆ ball i w) (loc : LocalEnergyDifferences e F (ball i w))
    {R : Op L} (hs : MFI.SupportedOn F R) (hh : R.IsHermitian)
    {g v : ℝ} (hg : 0 < g) (hn : ‖R‖ ≤ v) (small : 8*v ≤ g)
    (gap : ∀ s t : Config L, s ≠ t → (∀ j ∉ F, s j = t j) → g ≤ |e s-e t|) :
    ∃ S : unitaryGroup (Config L) ℂ, ControlledOn F (ball i w) (S : Op L) ∧
      (inEigenbasis S (diagonal (fun s => (e s : ℂ))+R)).IsDiag ∧ ‖(S : Op L)-1‖ ≤ 4*2^F.card*v/g := by
  have hi := i.isLt
  obtain ⟨c,b,ha,hm⟩ := exists_block (i.val-w) (min L (i.val+w+1)-(i.val-w))
    (by omega) (by omega : _ ≤ L)
  have eq : HeavyTail.blockSites c b = ball i w := by
    ext x
    simp only [HeavyTail.blockSites,ball,Finset.mem_filter,Finset.mem_univ,true_and,HeavyTail.index_eq_iff,ha,hm]
    have := x.isLt
    omega
  rw [← eq] at sub loc ⊢
  exact loc.rotate c b sub hs hh hg hn small fun s t h out _ => gap s t h out

end BoundedMBL
