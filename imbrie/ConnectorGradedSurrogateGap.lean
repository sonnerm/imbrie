import imbrie.ConnectorGradedSurrogateSlope
import imbrie.ConnectorGradedCountSharper
import imbrie.EndpointPivotDressed
import imbrie.ConnectorGradedSurrogateLocality

/-! # Connector-graded gaps on joint pivot fibers

The gap remainder has a globally defined representative on every pivot fiber.
The kernel decays by one power of 7 · sharperBase · slopeRate per six sites
from the flip set. It is uniform in the number of mask sites.
-/
noncomputable section
open MBL Finset Filter MeasureTheory
namespace ImbrieModel.GraphRotation.ConnectorGraded.Surrogate
open ImbrieModel.GraphRotation.ConnectorGraded.Positive
open ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper (sharperBase one_le_sharperBase liveAtom_card_sharper)
open Slope GraphFloorResponse GraphPhysicalClasses Multiscale Multiscale.JointWindow
variable {L N : ℕ}
attribute [local instance] Classical.propDecidable

/-- Installed-atom contribution to the reset-window divisor. -/
def gapRem (ε κ α γ : ℝ) (o : ℤ) (N k : ℕ) (a t : Config L) (l r : ℕ) (ω : Disorder) :=
  dw (snap ε κ α γ ω o L N k).con a t l r - gap (bareEnergy ω o) a (reset l r t)

/-- A lower bound on every degree contributing at y, given any lower bound
on its distance from the flip sites. -/
def distanceDegree (n : ℕ) := max 1 ((n+5)/6)

/-- Every installed atom has degree at least two. Bare degree-one labels
flip a spin, and installation requires a diagonal row. -/
private theorem atom_two (L N k : ℕ) (Y : (cfamily L N k).atoms.Label) :
    2 ≤ (cfamily L N k).atoms.degree Y := by
  have cut2 (k : ℕ) : 2 ≤ cut (k+1) := by
    induction k with
    | zero => exact first_cuts.2.1.ge
    | succ k ih => exact ih.trans (cut_mono _)
  induction k with
  | zero => exact Empty.elim Y
  | succ k ih =>
    rcases Y with Y | i
    · exact ih Y
    · cases k with
      | zero =>
        let z : Fin L := i.val
        have hz : (Pi.single z (1 : Fin 2) : Config L) z = 0 := congrFun i.property.2 z
        rw [Pi.single_eq_same] at hz
        exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hz)
      | succ k => exact (cut2 k).trans (clower L N (k+1) i.val)

theorem gapRem_field {ε κ α γ : ℝ} (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hγ : |γ| ≤ 2 * (3 * ε^α)) (ω : Disorder) (hω : ∀ z, |transverse ω z| ≤ 1)
    (small : 7 * sharperBase * slopeRate ε κ α ≤ 1/2)
    (o y : ℤ) (N k : ℕ) (a t : Config L) (l r n : ℕ)
    (far : ∀ m ∈ maskSites a, n ≤ (y - (o + m.val)).natAbs) (x : ℝ) :
    ∃ v, HasDerivAt (fun z => gapRem ε κ α γ o N k a t l r (setField ω y z)) v x ∧
      |v| ≤ 4 * (7 * sharperBase * slopeRate ε κ α) ^ distanceDegree n := by
  let F := cfamily L N k
  let σ := slopeRate ε κ α
  have σ0 : 0 ≤ σ := by dsimp [σ]; rw [slopeRate_eq]; positivity
  have K0 := zero_le_one.trans one_le_sharperBase
  choose A hA bA using (run_field_slope he ω o y L N k x hε hκ hγ hω small).2
  let X := fieldFiber ε κ α γ ω o y L N k
  let E := conSlope F (bareSlope o y) A
  have hE : ∀ c s, HasDerivAt (fun z => (X z).con c s) (E c s) x := by
    rintro (_ | Y) s
    · exact (bare_hasDerivAt ω o y s x).congr_of_eventuallyEq (Eventually.of_forall fun z =>
        congrFun (snap_good he κ α γ (setField ω y z) o L N k).bare s)
    · exact hA Y s
  have h := dw_hasDerivAt (fun z => (X z).con) E x hE a t l r
  refine ⟨_, h.fun_sub ((bare_hasDerivAt ω o y _ x).fun_sub (bare_hasDerivAt ω o y _ x)), ?_⟩
  have support (Y : F.atoms.Label) (ne : ∃ s, A Y s ≠ 0) :
      LiveAtom L N k Y ∧ ∃ j : Fin L, o + (j.val : ℤ) = y ∧
      F.atomLeft Y ≤ j.val + 3*F.atoms.degree Y ∧ j.val ≤ F.atomRight Y + 3*F.atoms.degree Y := by
    obtain ⟨s,hs⟩ := ne
    have varies : ¬ ∀ z, (X z).atomRows Y s = (X x).atomRows Y s := by
      intro same
      exact hs ((hA Y s).unique ((hasDerivAt_const x ((X x).atomRows Y s)).congr_of_eventuallyEq
        (Eventually.of_forall same)))
    constructor
    · by_contra dead
      apply varies
      have zero (z : ℝ) : (X z).atomRows Y s = 0 := by
        by_contra nz
        exact dead ((snap_live he κ α γ (setField ω y z) o L N k).2 Y ⟨s,nz⟩)
      exact fun z => (zero z).trans (zero x).symm
    · by_contra miss
      apply varies
      intro z
      apply congrFun ((field_locality he κ α γ o L N (setField ω y z).1 (setField ω y x).1 ω.2 k).2 Y ?_)
      intro j hl hr
      have neq : o + (j.val : ℤ) ≠ y := fun eq => miss ⟨j,eq,hl,hr⟩
      simp [setField,Function.update_of_ne neq]
  let T := univ.filter fun Y : F.atoms.Label => (∃ s, A Y s ≠ 0) ∧
    ∃ m ∈ maskSites a, F.atomLeft Y ≤ m.val ∧ m.val ≤ F.atomRight Y
  have cutD (Y : F.atoms.Label) (hY : Y ∈ T) : distanceDegree n ≤ F.atoms.degree Y := by
    obtain ⟨ne,m,hm,ml,mr⟩ := (mem_filter.mp hY).2
    obtain ⟨lv,j,addr,jl,jr⟩ := support Y ne
    have span : F.atomRight Y + 1 ≤ F.atomLeft Y + 3*F.atoms.degree Y := liveAtom_span L N k Y lv
    have dist := far m hm
    rw [← addr, add_sub_add_left_eq_sub] at dist
    have pos : 1 ≤ F.atoms.degree Y := Bounds.atoms_pos L N k Y
    unfold distanceDegree
    omega
  have count (d : ℕ) : (((T.filter fun Y => F.atoms.degree Y = d).card : ℕ) : ℝ) ≤
      (7*sharperBase)^d := by
    let near := nearSites L (y-o).toNat (6*d)
    have sub : (T.filter fun Y => F.atoms.degree Y = d) ⊆ near.biUnion (liveAtoms L N k d) := by
      intro Y hY
      obtain ⟨hY,deg⟩ := mem_filter.mp hY
      obtain ⟨lv,j,addr,jl,jr⟩ := support Y (mem_filter.mp hY).2.1
      have ⟨al,ar⟩ := atomAnchor_mem k Y
      have span := liveAtom_span L N k Y lv
      refine mem_biUnion.mpr ⟨_, mem_nearSites.mpr ?_, mem_liveAtoms.mpr ⟨deg,rfl,lv⟩⟩
      change F.atomLeft Y ≤ _ at al
      change _ ≤ F.atomRight Y at ar
      change F.atomRight Y + 1 ≤ F.atomLeft Y + 3*F.atoms.degree Y at span
      omega
    by_cases hd : 2 ≤ d
    case neg =>
      have empty : (T.filter fun Y => F.atoms.degree Y = d) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro Y hy
        exact hd ((mem_filter.mp hy).2 ▸ atom_two L N k Y)
      rw [empty, card_empty, Nat.cast_zero]
      exact pow_nonneg (by linarith) _
    have width : (2*((6*d : ℕ) : ℝ)+1) ≤ (7:ℝ)^d := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
      have b := one_add_mul_le_pow (n := n) (by norm_num : (-2:ℝ) ≤ 6)
      norm_num at b
      push_cast
      rw [pow_add]
      norm_num
      linarith
    have p0 := pow_nonneg K0 d
    calc
      _ ≤ ((near.biUnion (liveAtoms L N k d)).card : ℝ) := by exact_mod_cast card_le_card sub
      _ ≤ ∑ j ∈ near, ((liveAtoms L N k d j).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _j ∈ near, sharperBase^d := sum_le_sum fun j _ => liveAtom_card_sharper L N k d j
      _ = near.card * sharperBase^d := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (2*((6*d : ℕ) : ℝ)+1)*sharperBase^d := by
        apply mul_le_mul_of_nonneg_right _ p0
        exact_mod_cast nearSites_card (L := L) (y-o).toNat (6*d)
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right width p0
  have reads (Y : F.atoms.Label) :
      IntervalGraded.Reads (seg (F.atomLeft Y) (F.atomRight Y)) (A Y) := by
    intro s t eq
    have same (z : ℝ) := (snap_good he κ α γ (setField ω y z) o L N k).atomReads Y s t eq
    exact (hA Y s).unique ((hA Y t).congr_of_eventuallyEq (Eventually.of_forall same))
  have off (Y : F.atoms.Label) (hy : Y ∉ T) : dc E a t (some Y) l r = 0 := by
    by_cases ne : ∃ s, A Y s ≠ 0
    · apply gap_zero (reads Y)
      exact disjoint_left.mpr fun m hm hm' => hy (mem_filter.mpr
        ⟨mem_univ _,ne,m,hm',mem_seg.mp hm⟩)
    · push Not at ne
      simp [dc,gap,E,conSlope,ne]
  have tail := Bounds.degree_tail F.atoms.degree T (distanceDegree n) σ0
    (show 0 ≤ 7*sharperBase by linarith) small cutD count
  rw [dw_eq,Fintype.sum_option]
  change |gap (bareSlope o y) a (reset l r t) + _ - gap (bareSlope o y) a (reset l r t)| ≤ _
  rw [add_sub_cancel_left, ← sum_subset (subset_univ T) (fun Y _ hy => off Y hy)]
  calc
    _ ≤ ∑ Y ∈ T, |dc E a t (some Y) l r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ Y ∈ T, 2*σ^F.atoms.degree Y := sum_le_sum fun Y _ =>
      Bounds.dc_bound E a t (some Y) (bA Y) l r
    _ ≤ _ := by rw [← mul_sum]; linarith

/-- Each unit of distance contributes a factor θ when q ≤ θ⁶. -/
theorem spatial_decay {q θ : ℝ} (hq : 0 ≤ q) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (small : q ≤ θ^6) (n : ℕ) : q ^ distanceDegree n ≤ θ^n := by
  calc _ ≤ (θ^6)^distanceDegree n := pow_le_pow_left₀ hq small _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hθ hθ1 (by unfold distanceDegree; omega)

theorem gapRem_measurable (ε κ α γ : ℝ) (o : ℤ) (N k : ℕ) (a t : Config L) (l r : ℕ) :
    Measurable (gapRem ε κ α γ o N k a t l r ∘ clipTransverse) := by
  apply Measurable.comp _ clipTransverse_measurable
  have hc := (snap_continuous ε κ α γ o L N k).1
  have hb := (snap_continuous ε κ α γ o L N 0).1 none
  exact (((continuous_finsetSum _ fun c _ => hc c _).sub
    (continuous_finsetSum _ fun c _ => hc c _)).sub ((hb _).sub (hb _))).measurable

/-- Integer addresses of exactly the flipped spins. -/
def siteAddress (o : ℤ) (L : ℕ) : Fin L ↪ ℤ :=
  ⟨fun j => o+j.val, fun a b eq => Fin.ext (by dsimp at eq; omega)⟩

def gapSign (o : ℤ) (s : Config L) : ℤ → ℝ :=
  Function.extend (siteAddress o L) (fun i => spinSign (s i)) (fun _ => 0)

theorem gapSign_unit (o : ℤ) (a s : Config L) (y : ℤ)
    (hy : y ∈ (maskSites a).map (siteAddress o L)) : |gapSign o s y| = 1 := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hy
  rw [gapSign,(siteAddress o L).injective.extend_apply]
  simp only [spinSign]
  split <;> norm_num

def gapOffset (o : ℤ) (a s : Config L) (aux : Stream × Stream) :=
  gap (bareEnergy (0,aux) o) a s

theorem gapOffset_measurable (o : ℤ) (a s : Config L) : Measurable (gapOffset o a s) := by
  unfold gapOffset gap bareEnergy field bond
  fun_prop

theorem bare_gap_eq_row (ω : Disorder) (o : ℤ) (a s : Config L) :
    gap (bareEnergy ω o) a s = EndpointPivot.bareRow ((maskSites a).map (siteAddress o L))
      (gapSign o s) (gapOffset o a s) ω := by
  have eq (i : Fin L) : field ω (o+i.val)*spinSign (s i) -
      field ω (o+i.val)*spinSign ((s+a) i) =
        if a i ≠ 0 then 2*(spinSign (s i)*field ω (o+i.val)) else 0 := by
    simp only [Pi.add_apply]
    generalize field ω (o+i.val) = H
    generalize s i = b
    generalize a i = c
    fin_cases b <;> fin_cases c <;> norm_num [spinSign] <;> ring
  unfold EndpointPivot.bareRow
  rw [sum_map]
  simp only [gapSign,(siteAddress o L).injective.extend_apply]
  change gap (bareEnergy ω o) a s = 2 * (∑ i ∈ maskSites a, spinSign (s i)*field ω (o+i.val)) + _
  unfold gapOffset gap bareEnergy
  simp only [field,Pi.zero_apply,zero_mul,sum_const_zero,zero_add,bond]
  rw [show ∀ A B C D : ℝ, A+B-(C+D) = (A-C)+(B-D) by intros; ring]
  congr 1
  rw [← sum_sub_distrib,mul_sum]
  simp only [maskSites,sum_filter]
  exact sum_congr rfl fun i _ => eq i

/-- On a passing sample the physical window divisor equals the signed bare
row plus the surrogate remainder. -/
theorem physical_gap_eq_row {ε κ α γ : ℝ} (he : 0 < ε) (ω : Disorder) (o : ℤ)
    (N k : ℕ) (pass : cpassing γ ω o L N ε κ α k) (a t : Config L) (l r : ℕ) :
    dw (csnapshot γ ω o L N k).con a t l r =
      EndpointPivot.bareRow ((maskSites a).map (siteAddress o L)) (gapSign o (reset l r t))
        (gapOffset o a (reset l r t)) ω + gapRem ε κ α γ o N k a t l r ω := by
  rw [← bare_gap_eq_row, gapRem, snap_agrees he γ ω o L N k pass]
  ring

section Smooth
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private theorem word_smooth {ι : Type*} (mask : ι → Config L)
    (g : ι → Config L → V → ℝ) (hg : ∀ i s, ContDiff ℝ 1 (g i s))
    (a : Config L) (B : Config L → V → ℝ) (hB : ∀ s, ContDiff ℝ 1 (B s))
    (l : List ι) (s : Config L) :
    ContDiff ℝ 1 (fun x => GraphRecursion.row a (fun t => B t x)
      (l.map fun i => (mask i, fun t => g i t x)) s) := by
  induction l generalizing s with
  | nil => exact hB s
  | cons i l ih =>
    simp only [List.map_cons, GraphRecursion.row, GraphRecursion.out, List.map_map,
      Function.comp_def]
    exact ((hg i s).mul (ih _)).sub ((ih s).mul (hg i _))

private theorem coef_smooth {C : Type} [Fintype C] (e : V → C → Config L → ℝ)
    (a : Config L) (l₀ r₀ : ℕ) {m n : ℕ} (t : Config L)
    {inv : ℝ → ℝ} (hinv : ContDiff ℝ 1 inv)
    (he : ∀ c s, ContDiff ℝ 1 fun x => e x c s) (σ : ShellIdx C m n) :
    ContDiff ℝ 1 fun x => coefWith inv (e x) a l₀ r₀ t σ := by
  have hdc (c : C) (t' : Config L) (l r : ℕ) : ContDiff ℝ 1 fun x => dc (e x) a t' c l r :=
    (he c _).sub (he c _)
  have hdw (l r : ℕ) : ContDiff ℝ 1 fun x => dw (e x) a t l r :=
    (ContDiff.sum fun c _ => he c _).sub (ContDiff.sum fun c _ => he c _)
  have hI (l r : ℕ) : ContDiff ℝ 1 fun x => inv (dw (e x) a t l r) := hinv.comp (hdw l r)
  have hl (c : C) (l r : ℕ) : ContDiff ℝ 1 fun x => lch (e x) a t c l r :=
    (hdc c t l r).sub (hdc c t (l+1) r)
  have hr (c : C) (l r : ℕ) : ContDiff ℝ 1 fun x => rch (e x) a t c l r :=
    (hdc c t l (r+1)).sub (hdc c t l r)
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩ <;>
    simp only [coefWith]
  · exact hI _ _
  · exact ((hl _ _ _).neg.mul (hI _ _)).mul (hI _ _)
  · exact ((hr _ _ _).neg.mul (hI _ _)).mul (hI _ _)
  · exact ((((hr _ _ _).sub (hr _ _ _)).neg).mul (hI _ _)).mul (hI _ _)
  · exact ((((hl _ _ _).mul (hr _ _ _)).mul (hI _ _)).mul (hI _ _)).mul (hI _ _)
  · exact ((((hl _ _ _).mul (hr _ _ _)).mul (hI _ _)).mul (hI _ _)).mul (hI _ _)

private theorem snap_smooth (ε κ α γ : ℝ) (o : ℤ) (L N : ℕ) (ω : Disorder)
    (h : V → Stream) (hh : ∀ i : Fin L, ContDiff ℝ 1 (fun x => h x (o+i.val))) (k : ℕ) :
    let X := fun x => snap ε κ α γ (h x, ω.2) o L N k
    (∀ c s, ContDiff ℝ 1 fun x => (X x).con c s) ∧
      ∀ i s, ContDiff ℝ 1 fun x => (X x).rows i s := by
  induction k with
  | zero =>
    constructor
    · rintro (_ | Y) s
      · change ContDiff ℝ 1 (fun x => (∑ i : Fin L, h x (o+i.val) * spinSign (s i)) +
          ∑ j : Fin (L+1), bond ω (o+j.val-1) * leftSpin s j * rightSpin s j)
        exact (ContDiff.sum fun i _ => (hh i).mul contDiff_const).add contDiff_const
      · exact Empty.elim Y
    · intro i _
      exact contDiff_const (c := γ * transverse ω (o + ((i : Fin L).val : ℤ)))
  | succ k ih =>
    let F := cfamily L N k
    let hi := cut (k+1)
    let X := fun x => snap ε κ α γ (h x, ω.2) o L N k
    let g := fun x => cappedShell ε κ α F hi (X x)
    have hg (q : (shells F hi).Label) (s : Config L) : ContDiff ℝ 1 (fun x => g x q s) :=
      (cap_smooth _).comp ((ih.2 q.1.val s).mul (coef_smooth (fun x => (X x).con) _ _ _ _
        (floorInv_smooth _) ih.1 _))
    constructor
    · rintro (_ | (Y | i)) s
      · exact ih.1 none s
      · exact ih.1 (some Y) s
      · exact ih.2 i.val s
    · rintro (i | ⟨j,c⟩) s
      · exact ih.2 i.val s
      · change ContDiff ℝ 1 (fun x => layerRows (shells F hi) F.toFamily (g x)
          (fun i t => weight (accepted F.toFamily hi i) (j.val+1) * (X x).rows i t) (j.val+1) c s)
        simp_rw [layerRows_eq_ordered]
        apply ContDiff.sum
        intro w _
        exact contDiff_const.mul (word_smooth _ _ hg _ _ (ih.2 c.val.1) _ s)

end Smooth

/-- Use the bounded transverse representative, which equals the sample almost
everywhere under each disorder law. Pivot replacement varies only longitudinal fields. -/
theorem gapRem_hasSlopes {ε κ α γ : ℝ} (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hγ : |γ| ≤ 2 * (3 * ε^α)) (small : 7 * sharperBase * slopeRate ε κ α ≤ 1/2)
    (S : Finset ℤ) (o : ℤ) (N k : ℕ) (a t : Config L) (l r : ℕ)
    (distance : ℤ → ℕ) (far : ∀ y m, m ∈ maskSites a → distance y ≤ (y - (o + m.val)).natAbs) :
    EndpointPivot.Dressed.HasSlopes S (gapRem ε κ α γ o N k a t l r ∘ clipTransverse)
      (fun y => 4 * (7 * sharperBase * slopeRate ε κ α)^distanceDegree (distance y)) := by
  intro ω
  let Ω := clipTransverse ω
  let h := fun x : S → ℝ => (replacePivots S ω x).1
  let f := fun x : S → ℝ => gapRem ε κ α γ o N k a t l r (h x, Ω.2)
  have hh (i : Fin L) : ContDiff ℝ 1 (fun x => h x (o+i.val)) := by
    by_cases z : o+(i.val:ℤ) ∈ S
    · simpa only [h,replacePivots,Function.updateFinset,z,↓reduceDIte] using
        (contDiff_apply ℝ (fun _ : S => ℝ) ⟨_,z⟩ (n := 1))
    · simp only [h,replacePivots,Function.updateFinset,z,↓reduceDIte]
      exact contDiff_const
  have hc := (snap_smooth ε κ α γ o L N Ω h hh k).1
  have hb := (snap_smooth ε κ α γ o L N Ω h hh 0).1 none
  have hf : ContDiff ℝ 1 f := ((ContDiff.sum fun c _ => hc c _).sub
      (ContDiff.sum fun c _ => hc c _)).sub ((hb _).sub (hb _))
  refine ⟨fun x => fderiv ℝ f x, fun x => ⟨((hf.differentiable (by norm_num)) x).hasFDerivAt, ?_⟩⟩
  intro w
  have line (u : ℝ) : (h (Function.update x w u), Ω.2) = setField (h x, Ω.2) w.val u := by
    refine Prod.ext ?_ rfl
    funext j
    by_cases eq : j = w.val
    · subst j
      simp [h,replacePivots,setField,Function.updateFinset,w.property]
    · by_cases mem : j ∈ S
      · have ne : (⟨j,mem⟩ : S) ≠ w := fun z => eq (congrArg Subtype.val z)
        simp [h,replacePivots,setField,Function.updateFinset,mem,ne,eq]
      · simp [h,replacePivots,setField,Function.updateFinset,mem,eq]
  have fd : HasFDerivAt f (fderiv ℝ f x) (Function.update x w (x w)) := by
    rw [Function.update_eq_self]
    exact (hf.differentiable (by norm_num) x).hasFDerivAt
  have along := fd.comp_hasDerivAt (x w) (hasDerivAt_update x w (x w))
  obtain ⟨v,hv,bv⟩ := gapRem_field he hε hκ hγ (h x,Ω.2) (clipTransverse_bound ω)
    small o w.val N k a t l r (distance w.val) (far w.val) (x w)
  have eq := along.unique (hv.congr_of_eventuallyEq (Eventually.of_forall fun z =>
    congrArg (gapRem ε κ α γ o N k a t l r) (line z)))
  exact eq ▸ bv

/-- One physical reset-window divisor on the previous-pass event. A single
flipped pivot suffices, with a constant independent of the size of the mask. -/
theorem law_window (P : DisorderLaw) {ε κ α γ : ℝ} (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hγ : |γ| ≤ 2 * (3 * ε^α)) (o : ℤ) (N k : ℕ) (a t : Config L) (l r : ℕ)
    (p : Fin L) (hp : p ∈ maskSites a) (rad : ℝ) (hrad : 0 ≤ rad)
    (small : 7 * sharperBase * slopeRate ε κ α < 1/2) :
    law P {ω | cpassing γ ω o L N ε κ α k ∧ |dw (csnapshot γ ω o L N k).con a t l r| ≤ rad} ≤
      EndpointPivot.Dressed.dressedK P (4 * (7 * sharperBase * slopeRate ε κ α)) *
        ENNReal.ofReal rad := by
  let T : Finset Unit := {()}
  let piv : Unit → ℤ := fun _ => siteAddress o L p
  let I := (maskSites a).map (siteAddress o L)
  let s := reset l r t
  let rem := gapRem ε κ α γ o N k a t l r ∘ clipTransverse
  let q := 7 * sharperBase * slopeRate ε κ α
  have mem : piv () ∈ I := mem_map.mpr ⟨p,hp,rfl⟩
  have slopes := gapRem_hasSlopes he hε hκ hγ small.le (T.image piv) o N k a t l r
    (fun _ => 0) (fun _ _ _ => Nat.zero_le _)
  have rect := EndpointPivot.Dressed.law_dressed_group_rectangle P T (fun _ => I)
    (fun _ => gapSign o s) (fun _ => gapOffset o a s) (fun _ => gapOffset_measurable o a s)
    (fun _ => rem) (fun _ => gapRem_measurable ε κ α γ o N k a t l r) piv
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => mem)
    (fun _ _ => gapSign_unit o a s _ mem) (fun _ _ => 4*q)
    (fun _ _ => by simpa [distanceDegree,q] using slopes) (fun _ => 1) (fun _ => zero_lt_one)
    (η := 4*q) (by change q < 1/2 at small; linarith)
    (fun _ _ => by simp [EndpointPivot.Dressed.WeightedDominance,T,piv])
    (fun _ => rad) (fun _ _ => hrad)
  refine (measure_mono_ae ?_).trans (by simpa only [T,prod_singleton] using rect)
  filter_upwards [clipTransverse_ae P] with ω clip
  rintro ⟨pass,hit⟩ _ _
  rw [physical_gap_eq_row he ω o N k pass a t l r] at hit
  simpa only [rem,Function.comp_apply,clip,I,s] using hit

end ImbrieModel.GraphRotation.ConnectorGraded.Surrogate
