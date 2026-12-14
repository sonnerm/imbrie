import imbrie.ext.bounded_mbl.InteractionNorm
import imbrie.ext.bounded_mbl.SpectatorGenerator
import imbrie.ext.bounded_mbl.DressedTransition

/-! # Exponential control of spectator truncation on a physical window -/

open MBL Matrix MBL.Imbrie
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL
namespace Interaction

variable {L : ℕ} {ι : Type*} [Fintype ι]

/-- A nonzero interval term contains all the sites between any two of its
sites. This connects the cardinality in the weighted bound to distance. -/
def Intervals (A : Interaction L ι) := ∀ x, A.term x ≠ 0 → ∀ j ∈ A.region x, ∀ k ∈ A.region x,
    Finset.Icc j k ⊆ A.region x

theorem crossing_size {S : Finset (Fin L)} {i : Fin L} {r d : ℕ}
    (interval : ∀ j ∈ S, ∀ k ∈ S, Finset.Icc j k ⊆ S) (hit : ¬ Disjoint S (ball i r))
    (leaves : ¬ S ⊆ ball i (r+d)) : d ≤ S.card := by
  obtain ⟨j,hj,close⟩ := Finset.not_disjoint_iff.mp hit
  obtain ⟨k,hk,far⟩ := Finset.not_subset.mp leaves
  have jk := Finset.card_le_card (interval j hj k hk)
  have kj := Finset.card_le_card (interval k hk j hj)
  rw [Fin.card_Icc] at jk kj
  simp [ball] at close far
  omega

/-- The real diagonal energy of a finite interaction. -/
def energy (A : Interaction L ι) (s : Config L) := ∑ x, ((A.term x) s s).re

omit [Fintype ι] in
theorem diagonal_entry_congr (A : Interaction L ι) (x : ι) (p q : Config L)
    (hp : ∀ j ∈ A.region x, p j=q j) : ((A.term x) p p).re = ((A.term x) q q).re := by
  have fix := WeakLink.localize_eq_of_commute _ _ fun k hk M => (A.supported x k hk M).symm
  exact congrArg Complex.re (fixed_apply_congr fix hp hp (fun _ _ => rfl) (fun _ _ => rfl))

private theorem spectator_variation_on (A : Interaction L ι) {μ a : ℝ}
    (hμ : 0 ≤ μ) (bound : A.Bounded μ a) (F W : Finset (Fin L)) (d : ℕ)
    (crosses : ∀ x, A.term x ≠ 0 → ¬Disjoint (A.region x) F → ¬A.region x ⊆ W → d ≤ (A.region x).card)
    (s t : Config L) (same : ∀ j ∉ F,s j=t j) (z : Config L) :
    |(A.energy s-A.energy t)-(A.energy (splice W s z)-A.energy (splice W t z))| ≤
      4*Real.exp (-μ*d)*(F.card*a) := by
  let u := splice W s z
  let v := splice W t z
  let e (x : ι) (p : Config L) := ((A.term x) p p).re
  let change (x : ι) := (e x s-e x t)-(e x u-e x v)
  have read (x : ι) (p q : Config L) (hp : ∀ j ∈ A.region x, p j=q j) : e x p = e x q :=
    A.diagonal_entry_congr x p q hp
  have scalar (x : ι) (p : Config L) : |e x p| ≤ ‖A.term x‖ :=
    (Complex.abs_re_le_norm _).trans (entry_le_norm ..)
  have term (x : ι) : |change x| ≤ 4*Real.exp (-μ*d)*
      (if Disjoint F (A.region x) then 0 else A.weight μ x) := by
    by_cases dis : Disjoint F (A.region x)
    · have hp : ∀ j ∈ A.region x, s j=t j := fun j hj => same j (Finset.disjoint_left.mp dis.symm hj)
      have hq : ∀ j ∈ A.region x, u j=v j := by intro j hj; simp [u,v,splice,hp j hj]
      simp [change,dis,read x s t hp,read x u v hq]
    rw [ite_eq_right_iff.mpr (fun hc => (dis hc).elim)]
    by_cases sub : A.region x ⊆ W
    · have freeze (p : Config L) : e x p = e x (splice W p z) :=
        read x _ _ fun j hj => by simp [splice,sub hj]
      have zero : change x=0 := by dsimp only [change,u,v]; rw [← freeze s,← freeze t]; ring
      rw [zero,abs_zero]; exact mul_nonneg (by positivity) (weight_nonneg ..)
    by_cases zero : A.term x = 0
    · simp [change,e,weight,zero]
    have size := crosses x zero (fun h => dis h.symm) sub
    have scale : 1 ≤ Real.exp (-μ*d)*Real.exp (μ*(A.region x).card) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      have p := mul_nonneg hμ (sub_nonneg.mpr (Nat.cast_le.mpr size : (d:ℝ) ≤ _))
      linarith
    have up := mul_le_mul_of_nonneg_right scale (norm_nonneg (A.term x))
    have h1 := abs_le.mp (scalar x s)
    have h2 := abs_le.mp (scalar x t)
    have h3 := abs_le.mp (scalar x u)
    have h4 := abs_le.mp (scalar x v)
    dsimp only [change,weight]
    apply abs_le.mpr
    constructor <;> linarith
  change |(A.energy s-A.energy t)-(A.energy u-A.energy v)| ≤ _
  simp only [energy,← Finset.sum_sub_distrib]
  change |∑ x, change x| ≤ _
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun x _ => term x).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (touch_sum bound _) (by positivity)

/-- For flips in a radius-`r` core, all spectators outside radius `r+d`
together change the transition energy by at most an exponential in `d`.
Only terms meeting the flip core and leaving the window are charged. -/
theorem spectator_variation (A : Interaction L ι) (ints : A.Intervals) {μ a : ℝ}
    (hμ : 0 ≤ μ) (bound : A.Bounded μ a) (i : Fin L) (r d : ℕ) (s t : Config L)
    (same : ∀ j ∉ ball i r, s j=t j) (z : Config L) :
    let W := ball i (r+d)
    |(A.energy s-A.energy t)-(A.energy (splice W s z)-A.energy (splice W t z))| ≤
      4*Real.exp (-μ*d)*((ball i r).card*a) := by
  exact spectator_variation_on A hμ bound _ _ d (fun x nz => crossing_size (ints x nz)) s t same z

/-- For a disconnected flip set only the collars of its individual sites
must be kept. The cost depends on the number of flips, independently of
the distance between them. -/
theorem spectator_variation_flipSet (A : Interaction L ι) (ints : A.Intervals) {μ a : ℝ}
    (hμ : 0 ≤ μ) (bound : A.Bounded μ a) (F : Finset (Fin L)) (d : ℕ)
    (s t : Config L) (same : ∀ j ∉ F,s j=t j) (z : Config L) :
    let W := F.biUnion (fun i => ball i d)
    |(A.energy s-A.energy t)-(A.energy (splice W s z)-A.energy (splice W t z))| ≤
      4*Real.exp (-μ*d)*(F.card*a) := by
  apply spectator_variation_on A hμ bound F _ d _ s t same z
  intro x nz hit leaves
  obtain ⟨i,hi,hF⟩ := Finset.not_disjoint_iff.mp hit
  apply crossing_size (r := 0) (d := d) (i := i) (ints x nz)
  · exact Finset.not_disjoint_iff.mpr ⟨i,hi,by simp [ball]⟩
  · intro sub
    apply leaves
    exact sub.trans (by simpa using (Finset.subset_biUnion_of_mem (fun j => ball j d) hF))

/-- One passing physical interval controls a frozen local generator. Its
first-order error in the true diagonal background decays with the spectator
collar, including when the dressing has controlled physical tails. -/
theorem frozen_generator_of_box (A : Interaction L ι) (ints : A.Intervals) {μ a : ℝ}
    (hμ : 0 ≤ μ) (ha : 0 ≤ a) (bound : A.Bounded μ a) (i : Fin L) (r d p : ℕ)
    {J Δ g : ℝ} {ω : Disorder} {o : ℕ}
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    (U : unitaryGroup (Config L) ℂ) {ε k : ℝ} (he : 0 ≤ ε)
    (pull : ∀ X, MFI.SupportedOn (ball i (r+d)) X → X*X=0 →
      let Y := (Unitary.conjStarAlgAut ℂ (Op L) U).symm X
      let H := boxHam J Δ ω o L
      ∃ Z, MFI.SupportedOn (ball i p) Z ∧ ‖Z-Y‖ ≤ ε*‖Y‖ ∧ ‖H*(Z-Y)-(Z-Y)*H‖ ≤ k*‖Y‖)
    {R : Fin L → Op L} (T : Fin L → Finset (Fin L)) (hs : ∀ j, MFI.SupportedOn (T j) (R j))
    (form : inEigenbasis U (boxHam J Δ ω o L) = diagonal (fun s => (A.energy s : ℂ)) + ∑ j, R j)
    {h : ℝ} (hh : 0 < h)
    (budget : h ≤ (g*(1-ε-Real.sqrt (ε*(2+ε)))-4*k)/4 - 4*Real.exp (-μ*d)*((ball i r).card*a)
      - 2*∑ j ∈ Finset.univ.filter (fun j => ¬ Disjoint (T j) (ball i (r+d))), ‖R j‖)
    {V : Op L} (ctrl : ControlledOn (ball i r) (ball i (r+d)) V) (herm : V.IsHermitian) :
    let W := ball i (r+d)
    let η := 4*Real.exp (-μ*d)*((ball i r).card*a)
    let D := diagonal (fun s => (A.energy s : ℂ))
    ∃ S : Op L, ControlledOn (ball i r) W S ∧ star S = -S ∧ ‖S‖ ≤ (2/h)*‖V‖ ∧
      ‖swGenerator A.energy V-S‖ ≤ ((η/h)*(2/h))*‖V‖ ∧
      ‖S*D-D*S+(V-diagonal V.diag)‖ ≤ (η*(2/h))*‖V‖ := by
  let F := ball i r
  let W := ball i (r+d)
  let η := 4*Real.exp (-μ*d)*((ball i r).card*a)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  let e' (s : Config L) := A.energy (splice W s 0)
  let label (s : Config L) := fun j : {j // j ∉ F} => s j
  have out {s t : Config L} (eq : label s=label t) (j : Fin L) (hj : j ∉ F) :
      s j=t j := congrFun eq ⟨j,hj⟩
  have sector : ∀ s t, label s ≠ label t → V s t=0 := by
    intro s t ne
    apply ctrl.flips
    by_contra! heq
    exact ne (funext fun j => heq _ j.2)
  have sub : F ⊆ W := by intro j hj; simp [F,W,ball] at hj ⊢; omega
  have var := A.spectator_variation ints hμ bound i r d
  have gap (s t : Config L) (ne : s ≠ t) (agree : ∀ j ∉ F, s j=t j) :
      h ≤ |A.energy s-A.energy t| :=
    budget.trans (box.dressed_transition_gap_tail i hg U sub hη var he pull T hs form ne agree)
  have frozen (s t : Config L) (ne : s ≠ t) (eq : label s=label t) : h ≤ |e' s-e' t| := by
    apply gap
    · intro bad
      apply ne
      funext j
      by_cases hj : j ∈ W
      · simpa only [splice,hj,ite_true] using congrFun bad j
      · exact out eq j (fun h => hj (sub h))
    · intro j hj
      by_cases inside : j ∈ W <;> simp [splice,inside,out eq j hj]
  let S := swGenerator e' V
  have control : ControlledOn F W S := ⟨fun s t bad => by simp [S,swGenerator,ctrl.flips s t bad],
    swGenerator_frozen_support W A.energy ctrl.support⟩
  have changeE (s t : Config L) (eq : label s=label t) :
      |(A.energy s-A.energy t)-(e' s-e' t)| ≤ η := var s t (out eq) 0
  exact ⟨S,control,swGenerator_skew e' herm,swGenerator_bound label e' V sector hh frozen,
    swGenerator_difference label A.energy e' V sector hh hh hη (fun s t ne eq => gap s t ne (out eq)) frozen changeE,
    swGenerator_cancel_error label A.energy e' V sector hh hη frozen changeE⟩

end Interaction
end BoundedMBL
