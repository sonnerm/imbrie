import imbrie.ext.bounded_mbl.ClearPathMoment
import imbrie.ext.bounded_mbl.BareFieldGenerator

/-! # Any sequence of visits to bare XXZ hopping bonds

For a fixed labeled path on L+1 sites, group the scalar entry factors by
their left bond endpoint. At bond j, visit zero is its representative and
n(j) further visits may have any source configurations. Each target swaps
the two spins on that bond, including the reverse move. Arbitrary disorder
masks are allowed. Only enabled extra visits need a positive passing floor.
The representative is bounded by the unscreened inverse, so its mask needs
no locality or independence property. Sorting distinct bonds makes every
representative's right endpoint new for the preceding bare energy gaps. -/

open MBL Matrix MeasureTheory MBL.Imbrie
open scoped ENNReal Matrix.Norms.L2Operator Classical
noncomputable section
namespace BoundedMBL.BareBondPaths
open Multiscale

variable {L : ℕ}

/-- Computational label reached by exchanging the two neighboring spins. -/
def swapLabel (j : Fin L) (s : Config (L+1)) : Config (L+1) := s ∘ Equiv.swap j.castSucc j.succ

def bondGap (Δ : ℝ) (j : Fin L) (s : Config (L+1)) (ω : Disorder) : ℝ :=
  bareEnergy Δ ω 0 (L+1) s-bareEnergy Δ ω 0 (L+1) (swapLabel j s)

private theorem inactive {j : Fin L} {s : Config (L+1)} (same : s j.succ=swapLabel j s j.succ) :
    s=swapLabel j s := by
  have eq : s j.succ=s j.castSucc := by simpa [swapLabel] using same
  funext a
  by_cases left : a=j.castSucc
  · subst a; simpa [swapLabel] using eq.symm
  by_cases right : a=j.succ
  · subst a; exact same
  simp [swapLabel,Equiv.swap_apply_of_ne_of_ne left right]

/-- Resampling the right endpoint of a later physical bond leaves this
bare transition gap exactly unchanged, including all Ising spectators. -/
theorem earlier_gap_fixed (Δ : ℝ) {j a : Fin L} (old : j<a) (s : Config (L+1)) (ω : Disorder) (z : ℝ) :
    bondGap Δ j s (Function.update ω a.succ.val z)=bondGap Δ j s ω := by
  have l : a.succ≠j.castSucc := by
    intro eq
    have val := congrArg Fin.val eq
    change a.val+1=j.val at val
    change j.val<a.val at old
    omega
  have r : a.succ≠j.succ := fun e => old.ne (Fin.succ_inj.mp e).symm
  have fix : swapLabel j s a.succ=s a.succ := by simp [swapLabel,Equiv.swap_apply_of_ne_of_ne l r]
  have one := bareEnergy_field_secant Δ 0 a.succ s ω z (ω a.succ.val)
  have two := bareEnergy_field_secant Δ 0 a.succ (swapLabel j s) ω z (ω a.succ.val)
  simp only [zero_add,Function.update_eq_self,fix] at one two
  unfold bondGap
  linarith only [one,two]

/-- Distinct representatives use independent right-endpoint integrations.
No visit chronology or field-footprint assumption is supplied. -/
theorem representatives_moment (Δ : ℝ) (s : Fin L → Config (L+1)) (bonds : Finset (Fin L))
    {σ : ℝ} (hs : 0<σ) (small : σ<1) :
    (∫⁻ ω, ∏ j∈bonds, ENNReal.ofReal ((|bondGap Δ j (s j) ω|⁻¹)^σ) ∂law) ≤
      ENNReal.ofReal (((1/2:ℝ)^σ)/(1-σ))^bonds.card := by
  let X j (ω : Disorder) := ENNReal.ofReal ((|bondGap Δ j (s j) ω|⁻¹)^σ)
  let C := ENNReal.ofReal (((1/2:ℝ)^σ)/(1-σ))
  have mx (j : Fin L) : Measurable (X j) := (((((measurable_bareEnergy Δ 0 (s j)).sub
    (measurable_bareEnergy Δ 0 (swapLabel j (s j)))).abs).inv).pow_const σ).ennreal_ofReal
  have fiber (j : Fin L) (ω : Disorder) : (∫⁻ z, X j (Function.update ω j.succ.val z) ∂WeakLink.unif)≤C := by
    by_cases ne : s j j.succ≠swapLabel j (s j) j.succ
    · have ctl := bareFields Δ (fun _ => (∅ : Hulls (L+1))) (q:=0) le_rfl (fun _ => by simp)
      have price := (ctl.clearInvGap_fiber (by norm_num) j.succ (fun _ => s j) (fun _ => swapLabel j (s j))
        (fun _ => 0) ω (fun _ => ⟨rfl,rfl,rfl⟩) ne hs small).2
      simpa [clearInvGap,one_div,X,C,bondGap] using price
    · have same := inactive (not_ne_iff.mp ne)
      have zero (w : Disorder) : bondGap Δ j (s j) w=0 := sub_eq_zero.mpr (congrArg (bareEnergy Δ w 0 _) same)
      simp [X,zero,Real.zero_rpow hs.ne']
  change (∫⁻ ω, ∏ j∈bonds,X j ω ∂law)≤C^bonds.card
  induction bonds using Finset.induction_on_max with
  | empty => simp
  | insert a S last ih =>
    have outside : a∉S := fun hit => (last a hit).false
    let P (ω : Disorder) := ∏ j∈S,X j ω
    have mp : Measurable P := Finset.measurable_prod _ fun j _ => mx j
    have fixed (ω : Disorder) (z : ℝ) : P (Function.update ω a.succ.val z)=P ω := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [X,earlier_gap_fixed Δ (last j hj) (s j)]
    simp only [Finset.prod_insert outside,Finset.card_insert_of_notMem outside,pow_succ]
    change (∫⁻ ω, X a ω*P ω ∂law)≤_
    rw [show (∫⁻ ω, X a ω*P ω ∂law) = ∫⁻ ω, ∫⁻ z,
      X a (Function.update ω a.succ.val z)*P (Function.update ω a.succ.val z) ∂WeakLink.unif ∂law from
      Anderson.lintegral_resample WeakLink.unif a.succ.val (fun ω => X a ω*P ω) ((mx a).mul mp)]
    calc
      _ ≤ ∫⁻ ω, C*P ω ∂law := by
        apply lintegral_mono
        intro ω
        simp_rw [fixed]
        have mf : Measurable (fun z => X a (Function.update ω a.succ.val z)) := (mx a).comp (measurable_update ω)
        rw [lintegral_mul_const _ mf]
        exact mul_le_mul_left (fiber a ω) _
      _ = _ := lintegral_const_mul C mp
      _ ≤ _ := (mul_le_mul_right ih C).trans_eq (mul_comm ..)

/-- Actual XXZ entry with an arbitrary hard mask. -/
def maskedEntry (J Δ : ℝ) (j : Fin L) (s : Config (L+1)) (gate : Disorder → Prop) (ω : Disorder) : ℂ :=
  if gate ω then swGenerator (bareEnergy Δ ω 0 (L+1)) (cutBond J 0 j.castSucc) s (swapLabel j s) else 0

private theorem entry_bound (J Δ : ℝ) (j : Fin L) (s : Config (L+1)) (gate : Disorder → Prop) (ω : Disorder) :
    ‖maskedEntry J Δ j s gate ω‖ ≤ (2*|J|)*|bondGap Δ j s ω|⁻¹ := by
  by_cases on : gate ω
  · have hop := (entry_le_norm (cutBond J 0 j.castSucc) s (swapLabel j s)).trans (norm_cutBond_le J 0 j.castSucc)
    simpa only [maskedEntry,on,ite_true,swGenerator,Matrix.of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_inv,bondGap,mul_comm (2*|J|),abs_zero,add_zero] using mul_le_mul_of_nonneg_left hop
      (inv_nonneg.mpr (abs_nonneg (bondGap Δ j s ω)))
  · simp only [maskedEntry,on,ite_false,norm_zero]; positivity

/-- Arbitrary visits on each used bond. Only the repeated visits must pass
the floor; their masks may depend on every field in the chain. -/
theorem masked_path_moment (J Δ : ℝ) (bonds : Finset (Fin L)) (extra : Fin L → ℕ)
    (s : Fin L → ℕ → Config (L+1)) (gate : Fin L → ℕ → Disorder → Prop)
    {g σ : ℝ} (hg : 0<g) (hs : 0<σ) (small : σ<1)
    (pass : ∀ j∈bonds, ∀ l<extra j, ∀ ω, gate j (l+1) ω →
      s j (l+1)≠swapLabel j (s j (l+1)) → g≤|bondGap Δ j (s j (l+1)) ω|) :
    (∫⁻ ω, ∏ j∈bonds, ∏ l∈Finset.range (extra j+1),
      ENNReal.ofReal (‖maskedEntry J Δ j (s j l) (gate j l) ω‖^σ) ∂law) ≤
      ENNReal.ofReal (|J|^σ/(1-σ))^bonds.card *
      ENNReal.ofReal (((2*|J|)/g)^σ)^(∑ j∈bonds, extra j) := by
  let X j (ω : Disorder) := ENNReal.ofReal ((|bondGap Δ j (s j 0) ω|⁻¹)^σ)
  let C := ENNReal.ofReal (((1/2:ℝ)^σ)/(1-σ))
  let A := ENNReal.ofReal ((2*|J|)^σ)
  let D := ENNReal.ofReal (((2*|J|)/g)^σ)
  let Y j l (ω : Disorder) := ENNReal.ofReal (‖maskedEntry J Δ j (s j l) (gate j l) ω‖^σ)
  have mx (j : Fin L) : Measurable (X j) := (((((measurable_bareEnergy Δ 0 (s j 0)).sub
    (measurable_bareEnergy Δ 0 (swapLabel j (s j 0)))).abs).inv).pow_const σ).ennreal_ofReal
  have first (j : Fin L) (ω : Disorder) : Y j 0 ω≤A*X j ω := by
    dsimp only [Y,A,X]
    rw [← ENNReal.ofReal_mul (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (entry_bound ..) hs.le)
  have next (j : Fin L) (hj : j∈bonds) (l : ℕ) (hl : l<extra j) (ω : Disorder) : Y j (l+1) ω≤D := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (norm_nonneg _) _ hs.le
    by_cases on : gate j (l+1) ω
    · by_cases eq : s j (l+1)=swapLabel j (s j (l+1))
      · have zero : bondGap Δ j (s j (l+1)) ω=0 := sub_eq_zero.mpr (congrArg (bareEnergy Δ ω 0 _) eq)
        exact (entry_bound ..).trans (by simp [zero]; positivity)
      · have sep := pass j hj l hl ω on eq
        apply (entry_bound ..).trans
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hg sep) (by positivity)
    · simp only [maskedEntry,on,ite_false,norm_zero]; positivity
  have row (ω : Disorder) (j : Fin L) (hj : j∈bonds) :
      (∏ l∈Finset.range (extra j+1),Y j l ω)≤(A*X j ω)*D^(extra j) := by
    rw [Finset.prod_range_succ',mul_comm]
    apply mul_le_mul' (first j ω)
    simpa using (Finset.prod_le_prod (s:=Finset.range (extra j)) (g:=fun _ => D)
      fun l hl => next j hj l (Finset.mem_range.mp hl) ω)
  have moment := representatives_moment Δ (fun j => s j 0) bonds hs small
  have norm : A*C=ENNReal.ofReal (|J|^σ/(1-σ)) := by
    dsimp only [A,C]
    rw [← ENNReal.ofReal_mul (by positivity),← mul_div_assoc,← Real.mul_rpow (by positivity) (by norm_num)]
    rw [show 2*|J| * (1/2)=|J| by ring]
  change (∫⁻ ω, ∏ j∈bonds, ∏ l∈Finset.range (extra j+1),Y j l ω ∂law)≤_
  apply (lintegral_mono (fun ω => Finset.prod_le_prod (row ω))).trans
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum]
  have mP : Measurable (fun ω => ∏ j∈bonds,X j ω) := Finset.measurable_prod _ fun j _ => mx j
  have mA : Measurable (fun ω => A^bonds.card*(∏ j∈bonds,X j ω)) := measurable_const.mul mP
  rw [lintegral_mul_const _ mA,lintegral_const_mul _ mP]
  apply mul_le_mul_left
  rw [← norm,mul_pow]
  exact mul_le_mul_right moment _


/-- Chronological form of the grouped estimate. The first visit to each
bond can have any disorder-dependent mask, with no passing condition.
Every later use of that bond can also have its own mask. -/
theorem masked_walk_moment {N : ℕ} (J Δ : ℝ) (bond : Fin N → Fin L) (s : Fin N → Config (L+1))
    (gate : Fin N → Disorder → Prop) {g σ : ℝ} (hg : 0<g) (hs : 0<σ) (small : σ<1)
    (pass : ∀ q, (∃ t<q, bond t=bond q) → ∀ ω, gate q ω → s q≠swapLabel (bond q) (s q) →
      g≤|bondGap Δ (bond q) (s q) ω|) :
    let B := (Finset.univ.image bond).card
    (∫⁻ ω, ∏ q, ENNReal.ofReal (‖maskedEntry J Δ (bond q) (s q) (gate q) ω‖^σ) ∂law) ≤
      ENNReal.ofReal (|J|^σ/(1-σ))^B * ENNReal.ofReal (((2*|J|)/g)^σ)^(N-B) := by
  let bonds := Finset.univ.image bond
  let F j := Finset.univ.filter (fun q => bond q=j)
  let extra j := (F j).card-1
  have nonempty j (hj : j∈bonds) : (F j).Nonempty := by
    obtain ⟨q,_,eq⟩ := Finset.mem_image.mp hj
    exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩
  have card j (hj : j∈bonds) : extra j+1=(F j).card := by
    have pos := (nonempty j hj).card_pos
    dsimp only [extra]; omega
  let e j := (F j).orderEmbOfFin rfl
  have val j (a : Fin (F j).card) : bond (e j a)=j := (Finset.mem_filter.mp ((F j).orderEmbOfFin_mem rfl a)).2
  let src j (v : ℕ) := if h : v<(F j).card then s (e j ⟨v,h⟩) else 0
  let on j (v : ℕ) (ω : Disorder) := if h : v<(F j).card then gate (e j ⟨v,h⟩) ω else False
  have floor j (hj : j∈bonds) (l : ℕ) (hl : l<extra j) (ω : Disorder) :
      on j (l+1) ω → src j (l+1) ≠ swapLabel j (src j (l+1)) → g≤|bondGap Δ j (src j (l+1)) ω| := by
    have hpos : 0<(F j).card := (nonempty j hj).card_pos
    have idx : l+1<(F j).card := by have := card j hj; omega
    let a : Fin (F j).card := ⟨l+1,idx⟩
    let first : Fin (F j).card := ⟨0,hpos⟩
    have again : ∃ t<e j a, bond t=bond (e j a) := ⟨e j first,(e j).strictMono
      (show first<a by exact Nat.zero_lt_succ l),(val j first).trans (val j a).symm⟩
    simpa only [src,on,dite_eq_left idx,val j a,a] using pass (e j a) again ω
  have out := masked_path_moment J Δ bonds extra src on hg hs small floor
  let Y (q : Fin N) (ω : Disorder) := ENNReal.ofReal (‖maskedEntry J Δ (bond q) (s q) (gate q) ω‖^σ)
  have reindex (ω : Disorder) (j : Fin L) (hj : j∈bonds) : (∏ v∈Finset.range (extra j+1),
      ENNReal.ofReal (‖maskedEntry J Δ j (src j v) (on j v) ω‖^σ))=∏ q∈F j,Y q ω := by
    rw [card j hj,← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ a : Fin (F j).card,Y (e j a) ω := by
        apply Finset.prod_congr rfl
        intro a _
        simp only [src,on,dite_eq_left a.isLt,Y,val j a]
      _ = _ := by
        have eq := congrArg (fun U : Finset (Fin N) => ∏ q∈U,Y q ω) ((F j).map_orderEmbOfFin_univ rfl)
        simp only [Finset.prod_map] at eq
        exact eq
  have total (ω : Disorder) : (∏ j∈bonds, ∏ v∈Finset.range (extra j+1),
      ENNReal.ofReal (‖maskedEntry J Δ j (src j v) (on j v) ω‖^σ))=∏ q,Y q ω := by
    rw [Finset.prod_congr rfl (reindex ω)]
    exact Finset.prod_fiberwise_of_maps_to (fun q _ => Finset.mem_image_of_mem _ (Finset.mem_univ q)) (fun q => Y q ω)
  have count : (∑ j∈bonds,extra j)=N-bonds.card := by
    have c := Finset.card_eq_sum_card_image bond Finset.univ
    change Finset.univ.card = ∑ j∈bonds,(F j).card at c
    rw [← Finset.sum_congr rfl card,Finset.sum_add_distrib] at c
    simp only [Finset.card_univ,Fintype.card_fin,Finset.sum_const,smul_eq_mul,mul_one] at c
    omega
  simp_rw [total,count] at out
  exact out

/-- The actual radius-five XXZ sweep in every volume. Its gap certificate
is g/8 on each passing bond. Revisits therefore cost 16|J|/g, regardless
of the chronological sequence or the spatial extent of the pass masks. -/
theorem fieldGenerator_walk_moment {N : ℕ} (J Δ : ℝ) (bond : Fin N → Fin L)
    (s : Fin N → Config (L+1)) {g σ : ℝ} (hg : 0<g) (scale : 1056*|J|≤g) (hs : 0<σ) (small : σ<1) :
    let B := (Finset.univ.image bond).card
    (∫⁻ ω, ∏ q, ENNReal.ofReal (‖(fieldGenerator J Δ g ω).term (bond q).castSucc (s q) (swapLabel (bond q) (s q))‖^σ) ∂law) ≤
      ENNReal.ofReal (|J|^σ/(1-σ))^B * ENNReal.ofReal (((16*|J|)/g)^σ)^(N-B) := by
  let gate (q : Fin N) (ω : Disorder) := (bond q).castSucc ∉ failedMask J Δ g (L+1) ω
  have pass q (ω : Disorder) (on : gate q ω) (ne : s q≠swapLabel (bond q) (s q)) :
      g/8≤|bondGap Δ (bond q) (s q) ω| := by
    let j := bond q
    have passing : passingCore J Δ ω 0 id (fun _ => 5) (fun _ => g) j.castSucc := by
      by_contra bad
      exact on (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.succ_lt_succ j.isLt,bad⟩)
    apply passing_bare_sector_gap hg scale ω j.castSucc passing (s q) _ ne
    funext z
    have far := z.property
    have left : z.val≠j.castSucc := fun eq => far (by simp [eq,ball])
    have right : z.val≠j.succ := fun eq => far (by simp [eq,ball]; omega)
    change s q z.val=s q ((Equiv.swap j.castSucc j.succ) z.val)
    rw [Equiv.swap_apply_of_ne_of_ne left right]
  have moment := masked_walk_moment J Δ bond s gate (g:=g/8) (by positivity) hs small (fun q _ => pass q)
  have entry q ω : maskedEntry J Δ (bond q) (s q) (gate q) ω=
      (fieldGenerator J Δ g ω).term (bond q).castSucc (s q) (swapLabel (bond q) (s q)) := by
    by_cases bad : (bond q).castSucc ∈ failedMask J Δ g (L+1) ω <;>
      simp [maskedEntry,gate,fieldGenerator,bad]
  simp_rw [entry,show 2*|J|/(g/8)=16*|J|/g by ring] at moment
  exact moment

end BoundedMBL.BareBondPaths
