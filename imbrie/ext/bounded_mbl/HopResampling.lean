import imbrie.ext.bounded_mbl.EndpointResampling
import imbrie.ext.bounded_mbl.SpectatorShell

/-! # Two-site flip denominators for diagonal interactions -/

open MBL Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

theorem bareEnergy_field_secant (Δ : ℝ) (o : ℕ) (i : Fin L) (s : Config L)
    (ω : Disorder) (x y : ℝ) :
    bareEnergy Δ (Function.update ω (o+i.val) x) o L s-
      bareEnergy Δ (Function.update ω (o+i.val) y) o L s=(x-y)*(Anderson.zsign (s i)).re := by
  have eq := congrArg (fun M : Op L => (M s s).re) (boxHam_update_sub 0 Δ ω o i x y)
  simpa only [bareEnergy,Matrix.sub_apply,Complex.sub_re,Matrix.smul_apply,smul_eq_mul,
    Anderson.siteOp_pauli_two,diagonal_apply_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using eq

/-- A uniform endpoint Lipschitz bound on each correction to the bare
diagonal gives a linear anti-concentration bound for each labeled gap. -/
theorem law_dressed_gap_of_endpoint_lipschitz (E : Disorder → Config L → ℝ)
    (meas : ∀ s,Measurable fun ω => E ω s) (Δ : ℝ) (o : ℕ) (i : Fin L) {s t : Config L}
    (flip : s i ≠ t i)
    (lip : ∀ u ∈ ({s,t} : Finset (Config L)),∀ (ω : Disorder) (x y : ℝ),
      let corr z := E (Function.update ω (o+i.val) z) u-bareEnergy Δ (Function.update ω (o+i.val) z) o L u
      |corr x-corr y| ≤ |x-y|/2) (c ε : ℝ) :
    law {ω | |E ω s-E ω t-c| ≤ ε} ≤ ENNReal.ofReal ε := by
  let G := {ω | |E ω s-E ω t-c| ≤ ε}
  have mg : MeasurableSet G := measurableSet_le (((meas s).sub (meas t)).sub measurable_const).abs measurable_const
  let upd := fun p : Disorder × ℝ => Function.update p.1 (o+i.val) p.2
  have hm : (law.prod WeakLink.unif).map upd=law := Anderson.map_update_disorderLaw WeakLink.unif _
  calc
    _ = ∫⁻ ω,WeakLink.unif {x | upd (ω,x) ∈ G} ∂law := by
      conv_lhs => rw [← hm]
      rw [Measure.map_apply measurable_update' mg,Measure.prod_apply (measurable_update' mg)]
      rfl
    _ ≤ ∫⁻ _ω : Disorder,ENNReal.ofReal ε ∂law := by
      apply lintegral_mono
      intro ω
      apply unif_le_of_diameter
      intro x hx y hy
      let X := upd (ω,x)
      let Y := upd (ω,y)
      have get (u : Config L) (hu : u ∈ ({s,t} : Finset (Config L))) :
          |(E X u-E Y u)-(x-y)*(Anderson.zsign (u i)).re| ≤ |x-y|/2 := by
        rw [← bareEnergy_field_secant Δ o i u ω x y]
        convert lip u hu ω x y using 2
        dsimp [X,Y,upd]
        ring
      have h1 := get s (by simp)
      have h2 := get t (by simp)
      change |E X s-E X t-c| ≤ ε at hx
      change |E Y s-E Y t-c| ≤ ε at hy
      generalize s i = a at flip h1
      generalize t i = b at flip h2
      fin_cases a <;> fin_cases b <;> simp [Anderson.zsign] at flip h1 h2
      all_goals
        obtain ⟨a1,a2⟩ := abs_le.mp h1
        obtain ⟨b1,b2⟩ := abs_le.mp h2
        obtain ⟨c1,c2⟩ := abs_le.mp hx
        obtain ⟨d1,d2⟩ := abs_le.mp hy
        rcases le_total y x with le | le
        · rw [abs_of_nonneg (sub_nonneg.mpr le)] at *
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr le)] at *
          linarith
    _ = _ := by simp

/-- Only configurations on the two endpoint collars enter the finite
union bound for a hop. The inputs are weighted spatial locality and a
single-configuration small-window bound under the physical field law. -/
theorem law_some_hop_gap {κ : Type*} [Fintype κ] (D : Disorder → Interaction L κ)
    {μ a : ℝ} (hμ : 0 ≤ μ) (hi : ∀ ω,(D ω).Intervals) (hb : ∀ ω,(D ω).Bounded μ a)
    (i j : Fin L) (ne : i ≠ j) (d : ℕ) (ε δ : ℝ)
    (window : ∀ s : Config L,s i ≠ s j →
      law {ω | |(D ω).energy s-(D ω).energy (s ∘ Equiv.swap i j)| ≤ ε+8*Real.exp (-μ*d)*a} ≤ ENNReal.ofReal δ) :
    let W := ball i d ∪ ball j d
    law {ω | ∃ s : Config L,s i ≠ s j ∧ |(D ω).energy s-(D ω).energy (s ∘ Equiv.swap i j)| ≤ ε} ≤
      (2:ℝ≥0∞)^W.card*ENNReal.ofReal δ := by
  classical
  let F : Finset (Fin L) := {i,j}
  let W := ball i d ∪ ball j d
  have Weq : F.biUnion (fun k => ball k d)=W := by simp [F,W]
  have left : i ∈ W := Finset.mem_union_left _ (by simp [ball])
  have right : j ∈ W := Finset.mem_union_right _ (by simp [ball])
  let extn (p : W → Fin 2) (k : Fin L) := if h : k ∈ W then p ⟨k,h⟩ else 0
  let B (p : W → Fin 2) := {ω | (extn p) i ≠ (extn p) j ∧
    |(D ω).energy (extn p)-(D ω).energy (extn p ∘ Equiv.swap i j)| ≤ ε+8*Real.exp (-μ*d)*a}
  have each (p : W → Fin 2) : law (B p) ≤ ENNReal.ofReal δ := by
    by_cases h : extn p i ≠ extn p j
    · exact (measure_mono fun _ hw => hw.2).trans (window _ h)
    · simp [B,h]
  refine (measure_mono (t := ⋃ p,B p) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  · rintro ω ⟨s,op,small⟩
    let t := s ∘ Equiv.swap i j
    let p (k : W) := s k
    apply Set.mem_iUnion.mpr
    refine ⟨p,?_,?_⟩
    · simpa [p,extn,left,right] using op
    have same (k : Fin L) (hk : k ∉ F) : s k=t k := by
      have h : k ≠ i ∧ k ≠ j := by simpa [F] using hk
      simp [t,Equiv.swap_apply_of_ne_of_ne h.1 h.2]
    have var := (D ω).spectator_variation_flipSet (hi ω) hμ (hb ω) F d s t same 0
    dsimp only at var
    rw [Weq] at var
    have one : splice W s 0=extn p := by funext k; by_cases h : k ∈ W <;> simp [splice,extn,p,h]
    have two : splice W t 0=extn p ∘ Equiv.swap i j := by
      funext k
      by_cases ki : k=i
      · subst k; simp [t,splice,extn,p,left,right]
      by_cases kj : k=j
      · subst k; simp [t,splice,extn,p,left,right]
      by_cases h : k ∈ W <;> simp [t,splice,extn,p,h,Equiv.swap_apply_of_ne_of_ne ki kj]
    rw [one,two,show F.card=2 by simp [F,ne]] at var
    have ab := abs_sub_abs_le_abs_sub ((D ω).energy (extn p)-(D ω).energy (extn p ∘ Equiv.swap i j))
      ((D ω).energy s-(D ω).energy t)
    rw [abs_sub_comm ((D ω).energy (extn p)-_)] at ab
    change |(D ω).energy s-(D ω).energy t| ≤ ε at small
    push_cast at var
    linarith only [var,small,ab]
  · calc
      _ ≤ ∑ _p : W → Fin 2,ENNReal.ofReal δ := Finset.sum_le_sum fun p _ => each p
      _ = _ := by
        change (∑ _p : W → Fin 2, ENNReal.ofReal δ) = 2^W.card*ENNReal.ofReal δ
        simp [nsmul_eq_mul]

end BoundedMBL
