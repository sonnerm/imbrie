import imbrie.ext.bounded_mbl.SmoothHop

/-! # Exact field resampling at a site preserved by earlier hopping rotations -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

private def stepAngle (H : Op L) (p : Config L → Config L) (g : ℝ) (s : Config L) :=
  (if p s=s then 0 else (H s (p s)).re)*softInverse g ((H s s).re-(H (p s) (p s)).re)

private def hopStep (H : Op L) (p : Config L → Config L) (g : ℝ) :=
  let R := pairRows p (stepAngle H p g)
  R*H*star R

/-- Each stage reads its hopping amplitude and diagonal gap from the full
Hamiltonian after the preceding stages. -/
def hopSweep (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (H : Op L) : ℕ → Op L
  | 0 => H
  | n+1 => hopStep (hopSweep p g H n) (p n) (g n)

private theorem stepRows_unitary (H : Op L) (hH : H.IsHermitian) (p : Config L → Config L)
    (hp : Function.Involutive p) (g : ℝ) :
    pairRows p (stepAngle H p g) ∈ unitaryGroup (Config L) ℂ := by
  apply pairRows_unitary _ hp
  intro s
  by_cases fixed : p s=s
  · simp [stepAngle,fixed]
  · have other : s ≠ p s := (Ne.symm fixed)
    have re : (H (p s) s).re=(H s (p s)).re := by
      simpa only [Complex.star_def,Complex.conj_re] using congrArg Complex.re (hH.apply s (p s))
    simp only [stepAngle,hp s,fixed,other,ite_false,re,
      show (H (p s) (p s)).re-(H s s).re= -((H s s).re-(H (p s) (p s)).re) by ring,
      softInverse_neg,mul_neg]

private theorem pairRows_commute_spin (p : Config L → Config L) (θ : Config L → ℝ) (i : Fin L)
    (fresh : ∀ s,p s i=s i) : Commute (pairRows p θ) (siteOp i (pauli 2)) := by
  apply HeavyTail.commute_z_of_apply
  intro s t ne
  have left : t ≠ s := fun h => ne (by rw [h])
  have right : t ≠ p s := fun h => ne (by rw [h,fresh s])
  simp [pairRows,left,right]

theorem hopSweep_frame (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (H : Op L)
    (hH : H.IsHermitian) (n : ℕ) (inv : ∀ j < n,Function.Involutive (p j)) :
    ∃ U : unitaryGroup (Config L) ℂ,hopSweep p g H n=inEigenbasis U H ∧
      ∀ i : Fin L,(∀ j < n,∀ s,p j s i=s i) → Commute (U : Op L) (siteOp i (pauli 2)) := by
  induction n with
  | zero => exact ⟨1,by simp [hopSweep,inEigenbasis],fun _ _ => Commute.one_left _⟩
  | succ n ih =>
    obtain ⟨U,hU,preserved⟩ := ih (fun j hj => inv j (Nat.lt_succ_of_lt hj))
    let X := hopSweep p g H n
    have hX : X.IsHermitian := by rw [show X=inEigenbasis U H from hU]; exact isHermitian_inEigenbasis hH
    let V : unitaryGroup (Config L) ℂ := ⟨_,stepRows_unitary X hX _ (inv n (Nat.lt_succ_self _)) (g n)⟩
    refine ⟨V*U,?_,?_⟩
    · change inEigenbasis V X=_
      rw [show X=inEigenbasis U H from hU]
      simp [inEigenbasis,mul_assoc]
    · intro i fresh
      exact (pairRows_commute_spin _ _ i (fresh n (Nat.lt_succ_self _))).mul_left
        (preserved i (fun j hj => fresh j (Nat.lt_succ_of_lt hj)))

private theorem stepAngle_diagonal_add (H : Op L) (p : Config L → Config L) (g : ℝ)
    (q : Config L → ℂ) (preserved : ∀ s,q (p s)=q s) :
    stepAngle (H+diagonal q) p g=stepAngle H p g := by
  funext s
  by_cases fixed : p s=s
  · simp [stepAngle,fixed]
  · simp [stepAngle,fixed,diagonal_apply_ne _ (Ne.symm fixed),preserved]

/-- Any diagonal charge that is constant on each earlier rotation pair
passes through the entire sweep additively. -/
theorem hopSweep_diagonal_add (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (H : Op L)
    (hH : H.IsHermitian) (n : ℕ) (inv : ∀ j < n,Function.Involutive (p j))
    (q : Config L → ℂ) (preserved : ∀ j < n,∀ s,q (p j s)=q s) :
    hopSweep p g (H+diagonal q) n=hopSweep p g H n+diagonal q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let X := hopSweep p g H n
    have prev := ih (fun j hj => inv j (Nat.lt_succ_of_lt hj)) (fun j hj => preserved j (Nat.lt_succ_of_lt hj))
    obtain ⟨U,hU,_⟩ := hopSweep_frame p g H hH n (fun j hj => inv j (Nat.lt_succ_of_lt hj))
    have hX : X.IsHermitian := by rw [show X=inEigenbasis U H from hU]; exact isHermitian_inEigenbasis hH
    let R := pairRows (p n) (stepAngle X (p n) (g n))
    have unit : R*star R=1 := mem_unitaryGroup_iff.mp (stepRows_unitary X hX _ (inv n (Nat.lt_succ_self _)) _)
    have comm : Commute R (diagonal q) := by
      ext s t
      rw [mul_diagonal,diagonal_mul]
      by_cases eq : t=s
      · subst t; ring
      by_cases partner : t=p n s
      · rw [partner,preserved n (Nat.lt_succ_self _)]; ring
      · simp [R,pairRows,eq,partner]
    simp only [hopSweep,prev,hopStep,stepAngle_diagonal_add _ _ _ _ (preserved n (Nat.lt_succ_self _))]
    change R*(X+diagonal q)*star R=R*X*star R+diagonal q
    rw [mul_add,add_mul,comm.eq,mul_assoc (diagonal q),unit,mul_one]

/-- The full rotated Hamiltonian changes by exactly the bare on-site
term when every earlier pair preserves the site's computational spin. -/
theorem hopSweep_field_add (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (H : Op L)
    (hH : H.IsHermitian) (i : Fin L) (n : ℕ) (inv : ∀ j < n,Function.Involutive (p j))
    (fresh : ∀ j < n,∀ s,p j s i=s i) (a : ℂ) :
    hopSweep p g (H+a • siteOp i (pauli 2)) n=hopSweep p g H n+a • siteOp i (pauli 2) := by
  rw [Anderson.siteOp_pauli_two,← diagonal_smul]
  exact hopSweep_diagonal_add p g H hH n inv _ (fun j hj s => by simp [fresh j hj s])

theorem measurable_sweep_entry (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ)
    (o n : ℕ) (s t : Config L) : Measurable (fun ω => hopSweep p g (boxHam J Δ ω o L) n s t) := by
  induction n generalizing s t with
  | zero =>
    simp only [hopSweep,boxHam,chainHam,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ fun j _ =>
      ((Complex.measurable_ofReal.comp (measurable_pi_apply _)).mul measurable_const).add measurable_const
  | succ n ih =>
    let X ω := hopSweep p g (boxHam J Δ ω o L) n
    have m (a b : Config L) : Measurable (fun ω => X ω a b) := ih a b
    have ms := measurable_softInverse (g n)
    have ang (a : Config L) : Measurable (fun ω => stepAngle (X ω) (p n) (g n) a) := by
      unfold stepAngle
      split_ifs <;> fun_prop (disch := assumption)
    change Measurable (fun ω => (pairRows (p n) (stepAngle (X ω) (p n) (g n)) * X ω *
      star (pairRows (p n) (stepAngle (X ω) (p n) (g n)))) s t)
    simp only [mul_star_pairRows,pairRows_mul]
    fun_prop (disch := assumption)

/-- The physical resampling identity holds after an arbitrary finite number
of overlapping rotations avoiding flips at the resampled site. -/
theorem hopSweep_update_sub (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ)
    (ω : Disorder) (o : ℕ) (i : Fin L) (n : ℕ) (inv : ∀ j < n,Function.Involutive (p j))
    (fresh : ∀ j < n,∀ s,p j s i=s i) (x y : ℝ) :
    let H z := boxHam J Δ (Function.update ω (o+i.val) z) o L
    hopSweep p g (H x) n-hopSweep p g (H y) n=((x-y : ℝ) : ℂ) • siteOp i (pauli 2) := by
  intro H
  have eq : H x=H y+((x-y : ℝ) : ℂ) • siteOp i (pauli 2) := by
    rw [add_comm]; exact sub_eq_iff_eq_add.mp (boxHam_update_sub J Δ ω o i x y)
  rw [eq,hopSweep_field_add p g _ (boxHam_isHermitian ..) i n inv fresh,add_sub_cancel_left]

/-- Labeled diagonal transition in the actual rotated Hamiltonian. -/
def sweepGap (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ) (o n : ℕ)
    (s t : Config L) (ω : Disorder) : ℝ :=
  let H := hopSweep p g (boxHam J Δ ω o L) n
  (H s s).re-(H t t).re

theorem sweepGap_field_secant (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ)
    (o n : ℕ) (i : Fin L) (inv : ∀ j < n,Function.Involutive (p j))
    (fresh : ∀ j < n,∀ s,p j s i=s i) (s t : Config L) (ω : Disorder) (x y : ℝ) :
    sweepGap p g J Δ o n s t (Function.update ω (o+i.val) x)-
      sweepGap p g J Δ o n s t (Function.update ω (o+i.val) y)=
      (x-y)*((Anderson.zsign (s i)).re-(Anderson.zsign (t i)).re) := by
  let X z := hopSweep p g (boxHam J Δ (Function.update ω (o+i.val) z) o L) n
  have diag (u : Config L) : (X x u u).re-(X y u u).re=(x-y)*(Anderson.zsign (u i)).re := by
    have h := congrArg (fun A : Op L => (A u u).re) (hopSweep_update_sub p g J Δ ω o i n inv fresh x y)
    simpa only [X,Matrix.sub_apply,Complex.sub_re,Matrix.smul_apply,smul_eq_mul,Anderson.siteOp_pauli_two,
      diagonal_apply_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h
  change (X x s s).re-(X x t t).re-((X y s s).re-(X y t t).re)=_
  rw [mul_sub,← diag,← diag]
  ring

private theorem measurable_sweepWindow (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ)
    (o n : ℕ) (s t : Config L) (c ε : ℝ) :
    MeasurableSet {ω | |sweepGap p g J Δ o n s t ω-c| ≤ ε} :=
  measurableSet_le (((Complex.measurable_re.comp (measurable_sweep_entry p g J Δ o n s s)).sub
    (Complex.measurable_re.comp (measurable_sweep_entry p g J Δ o n t t))).sub measurable_const).abs measurable_const

/-- Conditional on any measurable history invariant under this resampling,
the fresh-endpoint window costs at most ε/2. -/
theorem law_inter_fresh_sweep_gap (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ)
    (o n : ℕ) (i : Fin L) (inv : ∀ j < n,Function.Involutive (p j))
    (fresh : ∀ j < n,∀ s,p j s i=s i) (s t : Config L) (flip : s i ≠ t i) (c ε : ℝ)
    {A : Set Disorder} (meas : MeasurableSet A)
    (fixed : ∀ ω x,Function.update ω (o+i.val) x ∈ A ↔ ω ∈ A) :
    law (A ∩ {ω | |sweepGap p g J Δ o n s t ω-c| ≤ ε}) ≤ law A*ENNReal.ofReal (ε/2) := by
  let G := {ω | |sweepGap p g J Δ o n s t ω-c| ≤ ε}
  have mg := meas.inter (measurable_sweepWindow p g J Δ o n s t c ε)
  let upd := fun z : Disorder × ℝ => Function.update z.1 (o+i.val) z.2
  have hm : (law.prod WeakLink.unif).map upd=law := Anderson.map_update_disorderLaw WeakLink.unif _
  calc
    _ = ∫⁻ ω,WeakLink.unif {x | upd (ω,x) ∈ A ∩ G} ∂law := by
      conv_lhs => rw [← hm]
      rw [Measure.map_apply measurable_update' mg,Measure.prod_apply (measurable_update' mg)]
      rfl
    _ ≤ ∫⁻ ω,A.indicator (fun _ => ENNReal.ofReal (ε/2)) ω ∂law := by
      apply lintegral_mono
      intro ω
      by_cases hw : ω ∈ A
      · rw [Set.indicator_of_mem hw]
        apply unif_le_of_diameter
        intro x hx y hy
        have dx := hx.2
        have dy := hy.2
        let gap z := sweepGap p g J Δ o n s t (upd (ω,z))
        change |gap x-c| ≤ ε at dx
        change |gap y-c| ≤ ε at dy
        have sec : gap x-gap y=(x-y)*((Anderson.zsign (s i)).re-(Anderson.zsign (t i)).re) :=
          sweepGap_field_secant p g J Δ o n i inv fresh s t ω x y
        have size : |(Anderson.zsign (s i)).re-(Anderson.zsign (t i)).re|=2 := by
          generalize s i=a at flip ⊢
          generalize t i=b at flip ⊢
          fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign] at *
        have h := congrArg abs sec
        rw [abs_mul,size,show gap x-gap y=(gap x-c)-(gap y-c) by ring] at h
        linarith only [h,abs_sub (gap x-c) (gap y-c),dx,dy]
      · rw [Set.indicator_of_notMem hw]
        have empty : {x | upd (ω,x) ∈ A ∩ G}=∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun x hx => hw ((fixed ω x).mp hx.1)
        change WeakLink.unif {x | upd (ω,x) ∈ A ∩ G} ≤ 0
        rw [empty,measure_empty]
    _ = _ := by rw [lintegral_indicator_const meas,mul_comm]

/-- Joint small-window bound along a deterministic sweep that exposes a
fresh flipped site at each tested hop. All gaps are evaluated with the
amplitudes and energies produced by the preceding exact conjugations. -/
theorem law_fresh_sweep_history (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ)
    (o : ℕ) (s : ℕ → Config L) (i : ℕ → Fin L) (c ε : ℕ → ℝ) (n : ℕ)
    (inv : ∀ j < n,Function.Involutive (p j))
    (fresh : ∀ j < n,∀ k < j,∀ u,p k u (i j)=u (i j))
    (flip : ∀ j < n,s j (i j) ≠ p j (s j) (i j)) :
    law {ω | ∀ j < n,|sweepGap p g J Δ o j (s j) (p j (s j)) ω-c j| ≤ ε j} ≤
      ∏ j ∈ Finset.range n,ENNReal.ofReal (ε j/2) := by
  let test (j : ℕ) (ω : Disorder) := |sweepGap p g J Δ o j (s j) (p j (s j)) ω-c j| ≤ ε j
  let A (m : ℕ) := {ω : Disorder | ∀ j < m,test j ω}
  have meas (m : ℕ) : MeasurableSet (A m) := by
    simp only [A,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurable_sweepWindow p g J Δ o j (s j) (p j (s j)) (c j) (ε j)
  change law (A n) ≤ _
  induction n with
  | zero => simp [A]
  | succ n ih =>
    have boundN (j : ℕ) (hj : j < n) := Nat.lt_succ_of_lt hj
    have before := ih (fun j hj => inv j (boundN j hj))
      (fun j hj => fresh j (boundN j hj)) (fun j hj => flip j (boundN j hj))
    have fixed (ω : Disorder) (x : ℝ) :
        Function.update ω (o+(i n).val) x ∈ A n ↔ ω ∈ A n := by
      have unchanged (j : ℕ) (hj : j < n) :
          sweepGap p g J Δ o j (s j) (p j (s j)) (Function.update ω (o+(i n).val) x)=
          sweepGap p g J Δ o j (s j) (p j (s j)) ω := by
        have h := sweepGap_field_secant p g J Δ o j (i n)
          (fun k hk => inv k (by omega)) (fun k hk => fresh n (by omega) k (by omega))
          (s j) (p j (s j)) ω x (ω (o+(i n).val))
        apply sub_eq_zero.mp
        simpa [fresh n (by omega) j hj (s j)] using h
      change (∀ j < n,test j _) ↔ _
      constructor <;> intro h j hj
      · simpa only [test,unchanged j hj] using h j hj
      · simpa only [test,unchanged j hj] using (show test j ω from h j hj)
    have eq : A (n+1)=A n ∩ {ω | test n ω} := by
      ext ω
      change (∀ j < n+1,test j ω) ↔ (∀ j < n,test j ω) ∧ test n ω
      exact ⟨fun h => ⟨fun j hj => h j (by omega),h n (by omega)⟩,fun h j hj => by
        by_cases e : j=n
        · simpa [e] using h.2
        · exact h.1 j (by omega)⟩
    rw [eq,Finset.prod_range_succ]
    exact (law_inter_fresh_sweep_gap p g J Δ o n (i n) (fun j hj => inv j (boundN j hj))
      (fresh n (Nat.lt_succ_self _)) (s n) (p n (s n)) (flip n (Nat.lt_succ_self _))
      (c n) (ε n) (meas n) fixed).trans (mul_le_mul_left before _)

/-- In particular, this applies to a sweep along consecutive physical
bonds from left to right. Each right endpoint may first occur at its test. -/
theorem law_fresh_bond_history (a b : ℕ → Fin L) (g : ℕ → ℝ) (J Δ : ℝ)
    (o : ℕ) (s : ℕ → Config L) (c ε : ℕ → ℝ) (n : ℕ)
    (newSite : ∀ j < n,∀ k < j,b j ≠ a k ∧ b j ≠ b k)
    (flip : ∀ j < n,s j (b j) ≠ s j (a j)) :
    let p (j : ℕ) (u : Config L) := u ∘ Equiv.swap (a j) (b j)
    law {ω | ∀ j < n,|sweepGap p g J Δ o j (s j) (p j (s j)) ω-c j| ≤ ε j} ≤
      ∏ j ∈ Finset.range n,ENNReal.ofReal (ε j/2) := by
  intro p
  apply law_fresh_sweep_history p g J Δ o s b c ε n
  · intro j _ u
    funext k
    simp [p]
  · intro j hj k hk u
    obtain ⟨l,r⟩ := newSite j hj k hk
    simp [p,Equiv.swap_apply_of_ne_of_ne l r]
  · intro j hj
    simpa [p] using flip j hj

/-- The hopping amplitude into a fresh site stays bounded by a local
hopping norm independently of the number of previous rotations. -/
theorem fresh_sweep_hopping_bound (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ)
    (ω : Disorder) (o n : ℕ) (i : Fin L) (inv : ∀ j < n,Function.Involutive (p j))
    (fresh : ∀ j < n,∀ s,p j s i=s i) (s t : Config L) (flip : s i ≠ t i) :
    ‖hopSweep p g (boxHam J Δ ω o L) n s t‖ ≤ 6*|J| := by
  let V := Interaction.hopping J L
  let K := (V.select fun k => i ∈ V.region k).total
  let F := (V.select fun k => ¬ i ∈ V.region k).total
  let D := boxHam 0 Δ ω o L+F
  let Z := siteOp i (pauli 2)
  have split : boxHam J Δ ω o L=D+K := by
    have e := boxHam_eq_zero_add_hopping (L := L) J Δ ω o
    change boxHam J Δ ω o L=boxHam 0 Δ ω o L+V.total at e
    rw [e,V.select_complement fun k => i ∈ V.region k]
    dsimp only [D,F,K]; abel
  have diagonal : Commute D Z := by
    apply Commute.add_left (commute_chainHam_zero ..)
    unfold F Interaction.total
    apply Commute.sum_left
    intro k _
    by_cases h : i ∈ V.region k
    · simp [Interaction.select,h]
    · simpa [Interaction.select,h] using (V.supported k i h (pauli 2)).symm
  have localNorm : ‖K‖ ≤ 6*|J| := by
    have bound : V.Bounded 0 (6*|J|) := by simpa [V] using Interaction.hopping_bounded J L (le_refl (0:ℝ))
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun k _ => ?_).trans (bound i))
    by_cases h : i ∈ V.region k <;> simp [Interaction.select,Interaction.weight,h]
  obtain ⟨U,hU,fixes⟩ := hopSweep_frame p g _ (boxHam_isHermitian J Δ ω o L) n inv
  have comm := fixes i fresh
  have adj : Commute (star (U : Op L)) Z := by
    simpa only [(isHermitian_siteOp_pauli i 2).star_eq] using comm.star_star
  have off := HeavyTail.apply_eq_zero_of_commute_z (inEigenbasis U D) i
    ((comm.mul_left diagonal).mul_left adj) s t flip
  rw [hU,split]
  have eq : inEigenbasis U (D+K)=inEigenbasis U D+inEigenbasis U K := by simp [inEigenbasis,mul_add,add_mul]
  rw [eq,Matrix.add_apply,off,zero_add]
  exact (entry_le_norm _ _ _).trans ((norm_inEigenbasis U K).le.trans localNorm)

end BoundedMBL
