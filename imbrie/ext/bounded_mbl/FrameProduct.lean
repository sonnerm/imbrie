import imbrie.ext.bounded_mbl.WeightTransport
import imbrie.ext.bounded_mbl.NonresonantStep

/-! # Local observables in products of interval rotations -/

open MBL Matrix NormedSpace MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL
namespace Interaction

variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Every nonzero term in the expansion meets the original site. -/
def Anchored (B : Interaction L κ) (i : Fin L) := ∀ x, B.term x ≠ 0 → i ∈ B.region x

omit [Fintype ι] [Fintype κ] in
private theorem anchored_nested (A : Interaction L ι) {B : Interaction L κ} {i : Fin L}
    (root : B.Anchored i) (n : ℕ) : (nested A B n).Anchored i := by
  induction n with
  | zero => exact root
  | succ n ih =>
    intro ⟨x,y⟩ nz
    apply Finset.mem_union_right
    apply ih y
    intro z
    exact nz (by simp [nested,bracket,z])

private theorem anchored_mass {B : Interaction L κ} {i : Fin L} (root : B.Anchored i) (μ : ℝ) :
    totalMass B μ = siteMass B μ i := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hi : i ∈ B.region x
  · simp [hi]
  have z : B.term x=0 := by by_contra nz; exact hi (root x nz)
  simp [weight,z,hi]

/-- A support decomposition of one observable in the common frame. -/
def ObservableExpansion (i : Fin L) (μ b : ℝ) (X : Op L) : Prop :=
  ∃ B : Interaction L (Finset (Fin L)), B.total=X ∧ B.Intervals ∧ B.Anchored i ∧ B.totalMass μ ≤ b

theorem ObservableExpansion.weaken {i : Fin L} {μ ν b : ℝ} {X : Op L}
    (hx : ObservableExpansion i μ b X) (h : ν ≤ μ) : ObservableExpansion i ν b X := by
  obtain ⟨B,eq,ints,root,hb⟩ := hx
  exact ⟨B,eq,ints,root,(Finset.sum_le_sum fun x _ => B.weight_mono h x).trans hb⟩

theorem observableExpansion_ball (i : Fin L) (w : ℕ) {X : Op L} (supp : MFI.SupportedOn (ball i w) X)
    (μ : ℝ) : ObservableExpansion i μ (Real.exp (μ*(ball i w).card)*‖X‖) X := by
  let B : Interaction L (Finset (Fin L)) := {
    region := fun _ => ball i w
    term := fun S => if S=∅ then X else 0
    supported := fun S => by split_ifs <;> first | exact supp | exact fun _ _ _ => Commute.zero_right _ }
  refine ⟨B,by simp [B,total],intervals_of_balls (fun _ => i) (fun _ => w) (fun _ => rfl),
    fun _ _ => by simp [B,ball],?_⟩
  unfold totalMass
  rw [Finset.sum_eq_single ∅]
  · simp [B,weight]
  · intro S _ ne; simp [B,weight,ne]
  · simp

/-- Apply a single exponential to an anchored observable, keeping the result
as a finite expansion in intervals with the same anchor and mass budget. -/
theorem ObservableExpansion.rotate {i : Fin L} {μ b : ℝ} {X : Op L} (hx : ObservableExpansion i μ b X)
    (A : Interaction L ι) (ints : A.Intervals) {a : ℝ} (ha : 0 ≤ a)
    (room : 2*a ≤ μ) (hA : A.Bounded μ a) :
    ObservableExpansion i (μ-2*a) b (exp A.total*X*exp (-A.total)) := by
  obtain ⟨B,eq,ib,root,hb⟩ := hx
  subst X
  let ν := μ-2*a
  let P (n : ℕ) := scaled (n.factorial : ℝ)⁻¹ (nested A B n)
  have ser : HasSum (fun n => (P n).total) (exp A.total*B.total*exp (-A.total)) :=
    (hasSum_conjugation A B).congr_fun fun n => by simp [P,scaled_total]
  have pr (n : ℕ) : (P n).Anchored i := by
    intro x nz
    exact anchored_nested A root n x (fun z => nz (by simp [P,scaled,z]))
  have zero (n : ℕ) (x) (he : (P n).region x=∅) : (P n).term x=0 := by
    by_contra nz
    have p := pr n x nz
    simp [he] at p
  let m (n : ℕ) := totalMass (nested A B n) ν/n.factorial
  obtain ⟨summ,mass⟩ := conjugation_mass_transport A B ha room hA
  have site (j : Fin L) (n : ℕ) : siteMass (P n) ν j ≤ m n := by
    rw [show siteMass (P n) ν j = (n.factorial : ℝ)⁻¹*siteMass (nested A B n) ν j from scaled_mass (by positivity) _ _ _,← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> first | exact le_rfl | exact weight_nonneg ..
  obtain ⟨R,rt,rb,reg,terms⟩ := resum (b := b) P (sub_nonneg.mpr room) ser zero (fun j => by
    have sm := Summable.of_nonneg_of_le (fun n => siteMass_nonneg (P n) ν j) (site j) summ
    exact ⟨sm,(sm.tsum_le_tsum (site j) summ).trans (mass.trans hb)⟩)
  have anchored : R.Anchored i := by
    intro S nz
    rw [reg]
    by_contra no
    apply nz
    rw [terms]
    have z (n : ℕ) : piece (P n) S = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with eq
      · by_contra ne
        exact no (eq ▸ pr n x ne)
      · rfl
    simp [z]
  exact ⟨R,rt,resum_intervals P (fun n => intervals_scaled (nested_intervals ints ib n) _) R reg terms,
    anchored,(anchored_mass anchored ν).le.trans (rb i)⟩

/-- Spatial truncation of the expansion controls its norm and the commutator
of the discarded part with the full physical Hamiltonian. -/
theorem ObservableExpansion.window {i : Fin L} {μ b : ℝ} {X : Op L}
    (hx : ObservableExpansion i μ b X) (hm : 0 < μ) (p : ℕ)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (fields : ∀ j : Fin L, |ω (o+j.val)| ≤ 1) :
    let H := boxHam J Δ ω o L
    ∃ Z, MFI.SupportedOn (ball i p) Z ∧ ‖Z-X‖ ≤ Real.exp (-μ*p)*b ∧
      ‖H*(Z-X)-(Z-X)*H‖ ≤ 6*(1+2*|J|+|Δ|)*(Real.exp (-(μ/2)*p)*(b/(μ/2))) := by
  obtain ⟨B,eq,ib,root,hb⟩ := hx
  subst X
  let W := ball i p
  let E := outside B W
  have long (x) (nz : E.term x ≠ 0) : p ≤ (E.region x).card := by
    have ne : B.term x≠0 := fun z => nz (by simp [E,outside,z])
    have leaves : ¬ B.region x ⊆ W := fun h => nz (by simp [E,outside,h])
    have hit := Finset.not_disjoint_iff.mpr ⟨i,root x ne,(by simp [ball] : i ∈ ball i 0)⟩
    change p ≤ (B.region x).card
    exact crossing_size (r := 0) (d := p) (ib x ne) hit (by simpa [W] using leaves)
  obtain ⟨nor,comm⟩ := physical_tail_bounds E J Δ ω o fields hm p long
  have bound : (∑ x,E.weight μ x) ≤ b := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) hb
    by_cases leave : B.region x ⊆ W
    · simpa [E,outside,weight,leave] using B.weight_nonneg μ x
    · simp [E,outside,weight,leave]
  refine ⟨B.total-E.total,inside_supported B W,?_,?_⟩
  · rw [show B.total-E.total-B.total= -E.total by abel,norm_neg]
    exact nor.trans (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)
  · rw [show B.total-E.total-B.total= -E.total by abel,mul_neg,neg_mul,
      show ∀ A B : Op L, -A - -B = -(A-B) by intros; abel,norm_neg]
    exact comm.trans (by gcongr)

/-- The model's canonical localization is within twice the error of any
supported approximant to the same dressed Pauli. -/
theorem ObservableExpansion.lbit_tail {i : Fin L} {μ b : ℝ} {U : unitaryGroup (Config L) ℂ}
    {s : Fin 3} (hx : ObservableExpansion i μ b (lbit U i s)) (hm : 0 < μ) (r : ℕ) :
    tail U i s r ≤ 2*Real.exp (-μ*r)*b := by
  let Y := lbit U i s
  obtain ⟨Z,supp,close,_⟩ := hx.window hm r 0 0 (fun _ => 0) 0 (by simp)
  have fix := WeakLink.localize_eq_of_commute _ _ fun j hj P => (supp j hj P).symm
  have ct := WeakLink.norm_sub_localize_le (ball i r) (Y-Z)
  rw [Anderson.localize_sub,fix,show Y-Z-(localize (ball i r) Y-Z)=Y-localize (ball i r) Y by abel,
    norm_sub_rev Y Z] at ct
  change ‖Y-localize (ball i r) Y‖ ≤ _
  calc
    _ ≤ 2*‖Z-Y‖ := ct
    _ ≤ 2*(Real.exp (-μ*r)*b) := by gcongr
    _ = _ := by ring

end Interaction

/-- After stage `n` the new rotation multiplies the common frame on the left. -/
def frameProduct (U : ℕ → unitaryGroup (Config L) ℂ) : ℕ → unitaryGroup (Config L) ℂ
  | 0 => 1
  | n+1 => U n * frameProduct U n

/-- A full product has an anchored expansion at weight `μ−2∑aⱼ`. The
generators can be different, need not commute, and may depend on the sample. -/
theorem frameProduct_expansion {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ)
    (a : ℕ → ℝ) (n : ℕ) {μ b : ℝ} {i : Fin L} {X : Op L}
    (hx : Interaction.ObservableExpansion i μ b X)
    (ints : ∀ j < n, (A j).Intervals) (ha : ∀ j < n, 0 ≤ a j)
    (bounds : ∀ j < n, (A j).Bounded μ (a j))
    (frame : ∀ j < n, (U j : Op L)=exp (A j).total) (skew : ∀ j < n, star (A j).total= -(A j).total)
    (room : 2*∑ j ∈ Finset.range n,a j ≤ μ) :
    Interaction.ObservableExpansion i (μ-2*∑ j ∈ Finset.range n,a j) b
      (star (frameProduct U n : Op L)*X*(frameProduct U n : Op L)) := by
  induction n generalizing X μ with
  | zero =>
    change Interaction.ObservableExpansion i _ b (star (1 : Op L)*X*1)
    simpa using hx
  | succ n ih =>
    let G := Interaction.scaled (-1) (A n)
    have gn : G.total = -(A n).total := by simp [G,Interaction.scaled_total]
    have bound : G.Bounded μ (a n) := by
      intro j
      calc
        _ = Interaction.siteMass (A n) μ j := by simp [G,Interaction.siteMass,Interaction.weight,Interaction.scaled]
        _ ≤ _ := bounds n (Nat.lt_succ_self _) j
    have ps : 0 ≤ ∑ j ∈ Finset.range n,a j :=
      Finset.sum_nonneg fun j hj => ha j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    rw [Finset.sum_range_succ] at room
    have localX := hx.rotate G (Interaction.intervals_scaled (ints n (Nat.lt_succ_self _)) _)
      (ha n (Nat.lt_succ_self _)) (by linarith only [ps,room]) bound
    have step : exp G.total*X*exp (-G.total) = star (U n : Op L)*X*(U n : Op L) := by
      rw [frame n (Nat.lt_succ_self _),star_exp,skew n (Nat.lt_succ_self _),gn,neg_neg]
    rw [step] at localX
    have it := ih localX (fun j hj => ints j (Nat.lt_succ_of_lt hj))
      (fun j hj => ha j (Nat.lt_succ_of_lt hj))
      (fun j hj => (bounds j (Nat.lt_succ_of_lt hj)).weaken (by linarith only [ha n (Nat.lt_succ_self _)]))
      (fun j hj => frame j (Nat.lt_succ_of_lt hj)) (fun j hj => skew j (Nat.lt_succ_of_lt hj))
      (by linarith only [room])
    have price : μ-2*a n-2*(∑ j ∈ Finset.range n,a j)=μ-2*(∑ j ∈ Finset.range (n+1),a j) := by
      rw [Finset.sum_range_succ]; ring
    rw [price] at it
    change Interaction.ObservableExpansion i _ b (star ((U n : Op L)*(frameProduct U n : Op L))*X*(_*_))
    simpa only [star_mul,mul_assoc] using it

/-- The operator and physical-commutator errors required by the gap transfer
hold uniformly in the number of completed stages at one remaining weight. -/
theorem frameProduct_window {κ : ℕ → Type} [∀ j,Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (U : ℕ → unitaryGroup (Config L) ℂ) (a : ℕ → ℝ) (n : ℕ) {μ ν : ℝ} (hν : 0 < ν)
    (room : 2*(∑ j ∈ Finset.range n,a j)+ν ≤ μ) (ints : ∀ j < n,(A j).Intervals)
    (ha : ∀ j < n,0 ≤ a j) (bounds : ∀ j < n,(A j).Bounded μ (a j))
    (frame : ∀ j < n, (U j : Op L)=exp (A j).total) (skew : ∀ j < n,star (A j).total = -(A j).total)
    (i : Fin L) (w p : ℕ) {X : Op L} (supp : MFI.SupportedOn (ball i w) X)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (fields : ∀ j : Fin L, |ω (o+j.val)| ≤ 1) :
    let Y := (Unitary.conjStarAlgAut ℂ (Op L) (frameProduct U n)).symm X
    let H := boxHam J Δ ω o L
    let f := Real.exp (μ*(ball i w).card)
    ∃ Z, MFI.SupportedOn (ball i p) Z ∧ ‖Z-Y‖ ≤ Real.exp (-ν*p)*f*‖Y‖ ∧
      ‖H*(Z-Y)-(Z-Y)*H‖ ≤ (6*(1+2*|J|+|Δ|)*Real.exp (-(ν/2)*p)/(ν/2)*f)*‖Y‖ := by
  let Y := (Unitary.conjStarAlgAut ℂ (Op L) (frameProduct U n)).symm X
  have normY : ‖Y‖=‖X‖ := by
    rw [← norm_inEigenbasis (frameProduct U n) Y]
    exact congrArg norm ((Unitary.conjStarAlgAut ℂ (Op L) (frameProduct U n)).apply_symm_apply X)
  have hx := frameProduct_expansion A U a n (Interaction.observableExpansion_ball i w supp μ)
    ints ha bounds frame skew (by linarith only [room,hν])
  have expY : Interaction.ObservableExpansion i ν (Real.exp (μ*(ball i w).card)*‖X‖) Y :=
    hx.weaken (by linarith only [room])
  obtain ⟨Z,hs,nor,comm⟩ := expY.window hν p J Δ ω o fields
  refine ⟨Z,hs,nor.trans_eq ?_,comm.trans_eq ?_⟩ <;> rw [normY] <;> ring

end BoundedMBL
