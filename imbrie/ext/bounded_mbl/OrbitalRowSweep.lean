import imbrie.ext.bounded_mbl.OrbitalRowLaw
import imbrie.ext.bounded_mbl.CutRowBudget
import imbrie.ext.bounded_mbl.SectorRowRepair

/-! # Exterior orbital rows through overlapping rotations on a finite set -/

open MBL Matrix MeasureTheory MBL.Imbrie MBL.LightCone BoundedRG BoundedRG.Jacobi
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation
variable {L n : ℕ}

/-- Every nonzero entry leaves the occupations outside W fixed. The entries
can themselves depend on the complete exterior configuration. -/
def preservesExterior (W : Finset (Fin L)) (V : Op L) :=
  ∀ s t : Config L, V s t≠0 → ∀ i∉W, s i=t i

private theorem preserves_star {W : Finset (Fin L)} {V : Op L} (h : preservesExterior W V) :
    preservesExterior W (star V) := by
  intro s t nz i out
  exact (h t s (by simpa [Matrix.star_apply] using nz) i out).symm

private theorem preserves_mul {W : Finset (Fin L)} {U V : Op L}
    (u : preservesExterior W U) (v : preservesExterior W V) : preservesExterior W (U*V) := by
  intro s t nz i out
  by_contra ne
  apply nz
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : U s a=0
  · rw [h,zero_mul]
  · have z : V a t=0 := by_contra fun k => ne ((u s a h i out).trans (v a t k i out))
    rw [z,mul_zero]

def exteriorWeight (W : Finset (Fin L)) (x : Fin L) (s t : Config L) : ℝ :=
  if s x=t x then 0 else (9/8:ℝ)^(((changedSites s t \ W).sup fun i => Nat.dist x.val i.val)/4)

def exteriorFlipRow (W : Finset (Fin L)) (x : Fin L) (X : Op L) (s : Config L) :=
  ∑ t, exteriorWeight W x s t*‖X s t‖

private theorem weight_nonneg (W : Finset (Fin L)) (x : Fin L) (s t : Config L) :
    0≤exteriorWeight W x s t := by unfold exteriorWeight; split <;> positivity

theorem exterior_le_full (W : Finset (Fin L)) (x : Fin L) (X : Op L) (s : Config L) :
    exteriorFlipRow W x X s ≤ weightedFlipRow X x s := by
  unfold exteriorFlipRow weightedFlipRow weightedFlipRowWith
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h : s x=t x
  · simp [exteriorWeight,h]
  · rw [ite_eq_left h]
    simp only [exteriorWeight,ite_eq_right h]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right
      (Finset.sup_mono (Finset.sdiff_subset : changedSites s t \ W ⊆ changedSites s t)))

private theorem weight_fixed {W : Finset (Fin L)} {x : Fin L} (out : x∉W)
    {s t a b : Config L} (sa : ∀ i∉W,s i=a i) (tb : ∀ i∉W,t i=b i) :
    exteriorWeight W x s t=exteriorWeight W x a b := by
  have same : changedSites s t \ W = changedSites a b \ W := by
    ext i
    by_cases hi : i∈W
    · simp [hi]
    · simp [changedSites,hi,sa i hi,tb i hi]
  simp only [exteriorWeight,same,sa x out,tb x out]

private def weightedEntries (W : Finset (Fin L)) (x : Fin L) (X : Op L) : Op L :=
  Matrix.of fun s t => (exteriorWeight W x s t : ℂ)*X s t

private theorem row_weighted (W : Finset (Fin L)) (x : Fin L) (X : Op L) (s : Config L) :
    SectorRepair.row (weightedEntries W x X) s=exteriorFlipRow W x X s := by
  simp [SectorRepair.row,weightedEntries,exteriorFlipRow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (weight_nonneg ..)]

private theorem conjugate_weighted {W : Finset (Fin L)} (U : unitaryGroup (Config L) ℂ)
    (fixes : preservesExterior W U) (x : Fin L) (out : x∉W) (X : Op L) :
    weightedEntries W x (inEigenbasis U X)=inEigenbasis U (weightedEntries W x X) := by
  ext s t
  simp only [weightedEntries,inEigenbasis,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul,
    Finset.mul_sum,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases sa : (U:Op L) s a=0
  · simp [sa]
  by_cases tb : (U:Op L) t b=0
  · simp [tb]
  rw [weight_fixed out (fixes s a sa) (fixes t b tb)]
  ring

private theorem block_row (W : Finset (Fin L)) (U : unitaryGroup (Config L) ℂ)
    (fixes : preservesExterior W U) (s : Config L) :
    SectorRepair.row U.val s ≤ Real.sqrt ((2:ℝ)^W.card) := by
  classical
  let F := Finset.univ.filter fun t : Config L => U.val s t≠0
  have eq : SectorRepair.row U.val s = ∑ t∈F,‖U.val s t‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ out
    have zero : U.val s t=0 := by_contra fun nz => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩)
    simp [zero]
  have card := card_agree_outside W s F fun t ht => fixes s t (Finset.mem_filter.mp ht).2
  have sq : ∑ t∈F,‖U.val s t‖^2 ≤ 1 := by
    refine (Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg ‖U.val s i‖)).trans ?_
    have h := column_sq_le U.valᴴ s
    simpa only [conjTranspose_apply,norm_star,Matrix.l2_opNorm_conjTranspose,
      CStarRing.norm_coe_unitary,one_pow] using h
  rw [eq]
  calc
    _ ≤ Real.sqrt F.card*Real.sqrt (∑ t∈F,‖U.val s t‖^2) := by
      simpa using Real.sum_mul_le_sqrt_mul_sqrt F (fun _ => (1:ℝ)) (fun t => ‖U.val s t‖)
    _ ≤ Real.sqrt ((2:ℝ)^W.card)*1 := mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast card))
      (Real.sqrt_le_one.mpr sq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := mul_one _

/-- A single factor 2^|W| bounds all mixing within each exterior fiber.
The weight measures the farthest changed orbital outside W. -/
theorem block_exterior_row (W : Finset (Fin L)) (U : unitaryGroup (Config L) ℂ)
    (fixes : preservesExterior W U) (x : Fin L) (out : x∉W) (X : Op L) {B : ℝ}
    (bound : ∀ s,exteriorFlipRow W x X s≤B) (s : Config L) :
    exteriorFlipRow W x (inEigenbasis U X) s ≤ (2:ℝ)^W.card*B := by
  let D := Real.sqrt ((2:ℝ)^W.card)
  have dn : 0≤D := Real.sqrt_nonneg _
  have bn : 0≤B := (Finset.sum_nonneg (fun t _ => mul_nonneg (weight_nonneg W x s t) (norm_nonneg _))).trans (bound s)
  have rows := block_row W U fixes
  have cols := block_row W (star U) (preserves_star fixes)
  rw [← row_weighted,conjugate_weighted U fixes x out]
  unfold inEigenbasis
  have h := SectorRepair.row_mul_le (U.val*weightedEntries W x X) _ s cols
  have h' := SectorRepair.row_mul_le U.val (weightedEntries W x X) s (fun a => (row_weighted W x X a).le.trans (bound a))
  refine h.trans ((mul_le_mul_of_nonneg_right (h'.trans (mul_le_mul_of_nonneg_right (rows s) bn)) dn).trans_eq ?_)
  change (D*B)*D=_
  rw [mul_right_comm,← sq,Real.sq_sqrt (by positivity)]

private theorem rotation_preserves {W : Finset (Fin L)} (m : Mask L) (inside : maskSites m ⊆ W)
    (g : ℝ) (X : Op L) (hh : X.IsHermitian) :
    preservesExterior W (generationRotation m g X hh) := by
  intro s t nz i out
  have same := (pairLabel_eq m.bits s t).mp (by_contra fun ne => nz (generation_paired m g X hh s t ne))
  rcases same with rfl|rfl
  · rfl
  · have non : m.bits i≠1 := fun eq => out (inside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩))
    have z : m.bits i=0 := by omega
    simp [z]

private theorem sweep_factors {H : Op L} (hh : H.IsHermitian) (W : Finset (Fin L))
    (g : ℝ) (ls : List (Mask L)) (S : SweepState H) (inside : ∀ m∈ls,maskSites m ⊆ W) :
    ∃ U : unitaryGroup (Config L) ℂ, preservesExterior W U ∧
      (SweepState.sweep hh g ls S).matrix=inEigenbasis U S.matrix := by
  induction ls generalizing S with
  | nil =>
    refine ⟨1,?_,by simp [SweepState.sweep,inEigenbasis]⟩
    intro s t nz i _
    have eq : s=t := by_contra fun ne => nz (Matrix.one_apply_ne ne)
    rw [eq]
  | cons m ms ih =>
    let R := generationRotation m g S.matrix (isHermitian_inEigenbasis hh)
    obtain ⟨V,hV,eq⟩ := ih (SweepState.visit hh g m S) (fun k hk => inside k (List.mem_cons_of_mem m hk))
    refine ⟨V*R,preserves_mul hV (rotation_preserves m (inside m List.mem_cons_self) g S.matrix (isHermitian_inEigenbasis hh)),?_⟩
    rw [SweepState.sweep,eq,SweepState.visit_matrix]
    simp [R,inEigenbasis,Matrix.mul_assoc]

/-- Simultaneously for all sources, windows omitting x, and all histories
confined to each window. The cost depends only on the number of active
orbitals and is independent of the number of returns. -/
theorem sweep_exterior_row_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (x : Fin (n+1)) :
    ∃ M : Disorder → ℝ, Measurable M ∧ Integrable M law ∧
      (∀ ω (W : Finset (Fin (n+1))), x∉W → ∀ (g : ℝ) (ls : List (Mask (n+1))),
        (∀ m∈ls,maskSites m ⊆ W) → ∀ s,
        let S := orbitalStart J Δ ω (n+1)
        let T := SweepState.sweep (H := BoundedMBL.hamiltonian J Δ (n+1) ω) (chainHam_isHermitian ..) g ls S
        exteriorFlipRow W x T.matrix s ≤ (2:ℝ)^W.card*M ω) ∧
      (∫ ω,M ω ∂law) ≤ orbitalRowConstant*flipScale J Δ := by
  obtain ⟨M,me,mi,dom,avg⟩ := orbital_weighted_row_law J Δ hJ small x
  refine ⟨M,me,mi,?_,avg⟩
  intro ω W out g ls inside s S T
  have hh : (BoundedMBL.hamiltonian J Δ (n+1) ω).IsHermitian := chainHam_isHermitian ..
  obtain ⟨U,fixes,eq⟩ := sweep_factors hh W g ls S inside
  change exteriorFlipRow W x (SweepState.sweep hh g ls S).matrix s≤_
  rw [eq]
  exact block_exterior_row W U fixes x out S.matrix (fun a => (exterior_le_full ..).trans (dom ω a)) s

private theorem gate_off_rows (m : Mask L) (g : ℝ) (X : Op L) (hh : X.IsHermitian)
    {a : ℝ} (angles : ∀ s, |Real.sin (generationAngle m g X s)|≤a) (s : Config L) :
    let U := generationRotation m g X hh
    SectorRepair.row (SectorRepair.off U.val) s≤a ∧ SectorRepair.row (SectorRepair.off U.val)ᴴ s≤a := by
  intro U
  have onlyPair (z t : Config L) (out : t≠m.swap z) : SectorRepair.off U.val z t=0 := by
    by_cases eq : z=t
    · simp [SectorRepair.off_at,eq]
    · simp [SectorRepair.off_at,U,generationRotation,pairRows,eq,Ne.symm eq,out]
  have paired (z : Config L) : ‖SectorRepair.off U.val z (m.swap z)‖≤a := by
    have val : SectorRepair.off U.val z (m.swap z)=(Real.sin (generationAngle m g X z):ℂ) := by
      simp only [SectorRepair.off_at,ite_eq_right (Ne.symm (m.moved z)),U,generationRotation,
        pairRows,Matrix.of_apply,ite_eq_right (m.moved z),ite_true,zero_add]
    rw [val,Complex.norm_real,Real.norm_eq_abs]
    exact angles z
  constructor
  · unfold SectorRepair.row
    rw [Finset.sum_eq_single (m.swap s) (fun t _ ne => by simp [onlyPair s t ne]) (by simp)]
    exact paired s
  · unfold SectorRepair.row
    simp only [conjTranspose_apply,norm_star]
    rw [Finset.sum_eq_single (m.swap s) (fun t _ ne => ?_) (by simp)]
    · simpa only [m.inv s] using paired (m.swap s)
    · have other : s≠m.swap t := fun eq => ne ((congrArg m.swap eq).trans (m.inv t)).symm
      simp [onlyPair t s other]

/-- The sum of all newly created hoppings flipping an unvisited orbital,
with exponential weight on the farthest exterior change. The same
integrable amplitude majorant controls every row and every absent target. -/
theorem firstVisit_new_row_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (m : Mask (n+1))
    (x : Fin (n+1)) (out : x∉maskSites m) {g : ℝ} (hg : 0<g) :
    ∃ M : Disorder → ℝ, Measurable M ∧ Integrable M law ∧
      (∀ ω (s : Config (n+1)),
        ∑ t∈Finset.univ.filter (fun t => (orbitalStart J Δ ω (n+1)).matrix s t=0),
          exteriorWeight (maskSites m) x s t * ‖(firstVisit J Δ g ω m).matrix s t‖ ≤
          3*(M ω)^2/(4*g)) ∧
      (∫ ω,M ω ∂law) ≤ (orbitalRowConstant+1)*flipScale J Δ := by
  obtain ⟨R,rm,ri,rows,ra⟩ := orbital_weighted_row_law J Δ hJ small x
  obtain ⟨P,pm,pi,amps,pa⟩ := free_frame_single_flip_law J Δ hJ small m.anchor
  refine ⟨fun ω => R ω+P ω,rm.add pm,ri.add pi,?_,?_⟩
  · intro ω s
    let S := orbitalStart J Δ ω (n+1)
    let hh : (BoundedMBL.hamiltonian J Δ (n+1) ω).IsHermitian := chainHam_isHermitian ..
    let herm := isHermitian_inEigenbasis (U := S.frame) hh
    let U := generationRotation m g S.matrix herm
    let W := maskSites m
    let T := Finset.univ.filter (fun t => S.matrix s t=0)
    let a := min 1 (P ω/g)
    have pn : 0≤P ω := (norm_nonneg _).trans (amps ω)
    have rn : 0≤R ω := (Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (norm_nonneg _)).trans (rows ω s)
    have an : 0≤a := le_min zero_le_one (div_nonneg pn hg.le)
    have angles (z : Config (n+1)) : |Real.sin (generationAngle m g S.matrix z)| ≤ a := by
      refine le_min (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) (Real.abs_sin_le_abs.trans ?_)
      apply (planeAngle_bound hg ..).trans
      apply div_le_div_of_nonneg_right _ hg.le
      have ne : z m.anchor ≠ m.swap z m.anchor := by simp [Mask.swap,m.flipped]
      have h := entry_le_norm (flipPart m.anchor S.matrix) z (m.swap z)
      rw [flipPart_apply,ite_eq_right ne] at h
      exact (Complex.abs_re_le_norm _).trans (h.trans (amps ω))
    have off := gate_off_rows m g S.matrix herm angles
    have weightRows (z : Config (n+1)) :
        SectorRepair.row (weightedEntries W x S.matrix) z ≤ R ω :=
      (row_weighted ..).le.trans ((exterior_le_full ..).trans (rows ω z))
    have gain := SectorRepair.new_entries U (weightedEntries W x S.matrix) an rn
      (fun z => (off z).1) (fun z => (off z).2) weightRows s T
      (fun t ht => by simp [weightedEntries,(Finset.mem_filter.mp ht).2])
    have fixed := rotation_preserves m (Finset.Subset.refl W) g S.matrix herm
    change ∑ t∈T,‖inEigenbasis U (weightedEntries W x S.matrix) s t‖ ≤ _ at gain
    rw [← conjugate_weighted U fixed x out] at gain
    have matrixEq : (firstVisit J Δ g ω m).matrix=inEigenbasis U S.matrix := SweepState.visit_matrix hh g m S
    rw [matrixEq]
    change ∑ t∈T,exteriorWeight W x s t*‖inEigenbasis U S.matrix s t‖ ≤ _
    simp only [weightedEntries,Matrix.of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg ..)] at gain
    refine gain.trans ?_
    have a1 : a≤1 := min_le_left ..
    have ap : a≤P ω/g := min_le_right ..
    have sq : a^2≤a := by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left a1 an
    calc
      _ ≤ (3*(P ω/g))*R ω := mul_le_mul_of_nonneg_right (by linarith only [sq,ap]) rn
      _ ≤ _ := by
        apply (le_div_iff₀ (by positivity : 0<4*g)).mpr
        have eq : 3*(P ω/g)*R ω*(4*g)=12*P ω*R ω := by field_simp; ring
        rw [eq]
        nlinarith only [sq_nonneg (P ω-R ω)]
  · rw [integral_add ri pi]
    linarith only [add_le_add ra pa]

/-- Exactly diagonalize the restriction to every fixed exterior configuration
in one common unitary. Matrix entries of the full conjugate inside the same
fiber agree with those of the conjugated restriction. -/
private theorem exact_exterior_blocks (W : Finset (Fin L)) (X : Op L) (herm : X.IsHermitian) :
    ∃ U : unitaryGroup (Config L) ℂ, preservesExterior W U ∧
      ∀ s t : Config L, s≠t → (∀ i∉W,s i=t i) → inEigenbasis U X s t=0 := by
  classical
  let q (s : Config L) (i : {i : Fin L // i∉W}) := s i
  obtain ⟨U,blocks,diag⟩ := sectorFrame q X herm
  have label (s a : Config L) (nz : U.val s a≠0) : q s=q a := by_contra fun ne => nz (blocks s a ne)
  refine ⟨U,fun s a nz i out => congrFun (label s a nz) ⟨i,out⟩,?_⟩
  intro s t ne same
  have qt : q s=q t := funext fun i => same i i.property
  have entry : inEigenbasis U X s t=inEigenbasis U (sectorPinch q X) s t := by
    simp only [inEigenbasis,Matrix.mul_apply,Finset.sum_mul,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    by_cases sa : U.val s a=0
    · simp [sa]
    by_cases tb : U.val t b=0
    · simp [tb]
    simp [sectorPinch,(label s a sa).symm.trans (qt.trans (label t b tb))]
  rw [entry,diag,diagonal_apply_ne _ ne]

/-- All internal hoppings vanish after one common block repair at arbitrary
density and interaction. Every exterior marked site retains its weighted
row bound with the same dimensional cost as an arbitrary confined sweep. -/
theorem exact_block_row_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) :
    ∃ M : Fin (n+1) → Disorder → ℝ,
      (∀ x, Measurable (M x) ∧ Integrable (M x) law ∧ (∫ ω,M x ω ∂law)≤orbitalRowConstant*flipScale J Δ) ∧
      ∀ ω (W : Finset (Fin (n+1))), ∃ U : unitaryGroup (Config (n+1)) ℂ,
        let Y := inEigenbasis U (orbitalStart J Δ ω (n+1)).matrix
        preservesExterior W U ∧
        (∀ s t,s≠t → (∀ i∉W,s i=t i) → Y s t=0) ∧
        ∀ x∉W,∀ s,exteriorFlipRow W x Y s ≤ (2:ℝ)^W.card*M x ω := by
  choose M me mi rows avg using orbital_weighted_row_law (n := n) J Δ hJ small
  refine ⟨M,fun x => ⟨me x,mi x,avg x⟩,?_⟩
  intro ω W
  let S := orbitalStart J Δ ω (n+1)
  have herm : S.matrix.IsHermitian := isHermitian_inEigenbasis (U := S.frame) (chainHam_isHermitian ..)
  obtain ⟨U,fixes,diag⟩ := exact_exterior_blocks W _ herm
  refine ⟨U,fixes,diag,?_⟩
  intro x out s
  exact block_exterior_row W U fixes x out S.matrix (fun a => (exterior_le_full ..).trans (rows x ω a)) s

end BoundedMBL.FreeRotation
