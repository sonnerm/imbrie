import imbrie.ext.bounded_mbl.ScaleClass
import imbrie.ext.bounded_mbl.ParentShellRepair
import imbrie.ext.properties.light_cone.LightCone

/-! # Pulling a label window back to the physical chain -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Multiscale

variable {L : ℕ}

private theorem depth_of_separated {i l j : Fin L} {r n : ℕ}
    (hl : l ∈ ball i r) (hj : j ∉ ball i n) (rn : r ≤ n) :
    n-r ≤ depth l j 0 ∧ j ≠ l := by
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at hl hj
  unfold depth Nat.dist
  constructor
  · omega
  · intro eq
    subst j
    omega

/-- A bound on the forward Pauli tails only at the input labels gives a
physical truncation bound for any operator supported there. The two local
conditional expectations avoid an expansion in Pauli strings. -/
theorem pull_window_of_tails (U : Frame L) (i : Fin L) (r n : ℕ) (rn : r ≤ n)
    (X : Op L) (supp : MFI.SupportedOn (ball i r) X) {a q : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (small : q < 1)
    (tails : ∀ l ∈ ball i r, ∀ j ∉ ball i n, ∀ b, tail U l b (depth l j 0) ≤ a*q^(depth l j 0)) :
    ‖inEigenbasis (star U) X-localize (ball i n) (inEigenbasis (star U) X)‖ ≤
      8*‖X‖*a*((ball i r).card:ℝ)*(q^(n-r)/(1-q)) := by
  let W := ball i r
  let P (j : Fin L) (b : Fin 3) := inEigenbasis U (siteOp j (pauli b))
  let cost (j : Fin L) := ∑ l ∈ W, 2*a*q^(depth l j 0)
  have approx (j : Fin L) (hj : j ∉ ball i n) (b : Fin 3) :
      ‖P j b-localize Wᶜ (P j b)‖ ≤ cost j := by
    rw [← MFI.opNorm_eq]
    have est := Anderson.opNorm_sub_localize_le Wᶜ (P j b) (fun l => 2*a*q^(depth l j 0)) (by
      intro l hl
      have hl' : l ∈ ball i r := by simpa [W] using hl
      have jne := (depth_of_separated hl' hj rn).2
      have sep : depth l j 0+0 < Nat.dist j l := by
        have ne : j.val ≠ l.val := fun h => jne (Fin.ext h)
        unfold depth Nat.dist
        omega
      have bound (b' : Fin 3) : opNorm (P j b*siteOp l (pauli b')-siteOp l (pauli b')*P j b) ≤
          2*a*q^(depth l j 0) := by
        dsimp only [P]
        rw [opNorm_inEigenbasis_bracket]
        apply (norm_bracket_lbit_le' U j l b' sep (localize_ball_siteOp j 0 (pauli b))).trans
        calc
          _ ≤ (2*1)*(a*q^(depth l j 0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Anderson.norm_siteOp_pauli_le j b) (by norm_num))
              (tails l hl' j hj b') (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      exact ⟨bound 0,bound 2⟩)
    simpa only [compl_compl,cost] using est
  have est := observableTail_le_sum' (star U) i n (fun j => 2*‖X‖*cost j) X (by
    intro j hj b
    have commute := commute_of_fixed_disjoint (disjoint_compl_right : Disjoint W Wᶜ)
      (WeakLink.localize_eq_of_commute X W (fun j hj Q => (supp j hj Q).symm))
      (localize_idem Wᶜ (P j b))
    have eq : lbit (star U) j b = P j b := by simp [P,lbit,inEigenbasis]
    rw [eq,show X*P j b-P j b*X =
        X*(P j b-localize Wᶜ (P j b))-(P j b-localize Wᶜ (P j b))*X by
      rw [mul_sub,sub_mul,commute.eq]; abel]
    exact (norm_comm_le ..).trans (mul_le_mul_of_nonneg_left (approx j hj b) (by positivity)))
  simp only [observableTail,MFI.opNorm_eq] at est
  refine est.trans ?_
  dsimp only [cost]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have geosum (l : Fin L) (hl : l ∈ W) :
      ∑ j ∈ (ball i n)ᶜ, q^(depth l j 0) ≤ 2*(q^(n-r)/(1-q)) := by
    have subset : (ball i n)ᶜ ⊆ (ball l (n-r))ᶜ := by
      intro j hj
      apply Finset.mem_compl.mpr
      have depth_ge := (depth_of_separated hl (Finset.mem_compl.mp hj) rn).1
      have ne := (depth_of_separated hl (Finset.mem_compl.mp hj) rn).2
      intro close
      simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at close
      have val_ne : j.val ≠ l.val := fun eq => ne (Fin.ext eq)
      unfold depth Nat.dist at depth_ge
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => pow_nonneg hq _)).trans
      (by simpa only [Nat.sub_zero] using sum_depth_pow_le l (Nat.zero_le (n-r)) hq small)
  have sumBound := Finset.sum_le_sum geosum
  simp only [Finset.sum_const,nsmul_eq_mul] at sumBound
  dsimp only [W] at sumBound ⊢
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sumBound (by positivity : 0≤2*a))
    (by positivity : 0≤2*‖X‖)).trans_eq (by ring)

/-- Pull an arbitrary label operator into a larger physical ball. The
required hull condition is local to the label window and its collar depth. -/
theorem ExteriorLocality.pull_window {p : Schedule} {k : ℕ} {H : Hulls L} {U : Frame L}
    (ext : ExteriorLocality p k H U) (i : Fin L) (r n : ℕ) (rn : r ≤ n)
    (clear : ∀ l ∈ ball i r, ClearAt H l (n-r)) (X : Op L) (supp : MFI.SupportedOn (ball i r) X) :
    ‖inEigenbasis (star U) X-localize (ball i n) (inEigenbasis (star U) X)‖ ≤
      8*‖X‖*p.allowance k*((ball i r).card:ℝ)*
        (Real.exp (-p.floor)^(n-r)/(1-Real.exp (-p.floor))) := by
  have pos := p.floor_pos
  apply pull_window_of_tails U i r n rn X supp (p.allowance_nn k) (Real.exp_pos _).le (by
    rw [Real.exp_lt_one_iff]; linarith)
  intro l hl j hj b
  let d := depth l j 0
  have hd := (depth_of_separated hl hj rn).1
  have h := ext l b d (fun I hI near => (clear l hl I hI near).trans hd)
  calc
    tail U l b d ≤ p.allowance k / Real.exp (p.floor*d) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)
    _ = p.allowance k*Real.exp (-p.floor)^d := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 2
      ring

/-- The pull cost with the untruncated input-window size. -/
def windowPullCost (p : Schedule) (k r n : ℕ) : ℝ :=
  8*p.allowance k*(2*(r:ℝ)+1)*(Real.exp (-p.floor)^(n-r)/(1-Real.exp (-p.floor)))

/-- A geometric shell series for the commutator with the physical XXZ
Hamiltonian. This price is independent of the chain length. -/
def windowPullFee (p : Schedule) (k r n : ℕ) (J Δ : ℝ) (m : ℕ) : ℝ :=
  6*(1+2*|J|+|Δ|)*(2*((n:ℝ)+m)+3)*(windowPullCost p k r (n+m)+windowPullCost p k r (n+m+1))

private theorem windowPullFee_summable (p : Schedule) (k r n : ℕ) (rn : r≤n) (J Δ : ℝ) :
    Summable (windowPullFee p k r n J Δ) := by
  let q := Real.exp (-p.floor)
  have hp : 0<q := Real.exp_pos _
  have hq : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos p.floor_pos)
  let A := 6*(1+2*|J|+|Δ|)*(8*p.allowance k*(2*(r:ℝ)+1)*q^(n-r)/(1-q))*(1+q)
  have geom := summable_geometric_of_lt_one hp.le hq
  have moment : Summable (fun m : ℕ => (m:ℝ)*q^m) := by
    have sums := summable_norm_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hp.le])
    convert sums using 1
    funext m
    rw [pow_one,Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _))]
  convert (geom.mul_left (A*(2*(n:ℝ)+3))).add (moment.mul_left (2*A)) using 1
  funext m
  have e : n+m-r = n-r+m := by omega
  have e' : n+m+1-r = n-r+m+1 := by omega
  simp only [windowPullFee,windowPullCost,e,e']
  change 6*(1+2*|J|+|Δ|)*(2*((n:ℝ)+m)+3)*
    (8*p.allowance k*(2*(r:ℝ)+1)*(q^(n-r+m)/(1-q))+
      8*p.allowance k*(2*(r:ℝ)+1)*(q^(n-r+m+1)/(1-q))) = _
  rw [pow_succ q (n-r+m),pow_add q (n-r) m]
  dsimp [A]
  ring

/-- The same clear collar controls both physical errors required by the
local gap test. Each shell of the pullback pays the commutator only on its
own support. -/
theorem ExteriorLocality.physical_pull {p : Schedule} {k : ℕ} {H : Hulls L} {U : Frame L}
    (ext : ExteriorLocality p k H U) (i : Fin L) (r n : ℕ) (rn : r≤n)
    (clear : ∀ l ∈ ball i r, ClearAt H l (n-r)) (J Δ : ℝ) (ω : Disorder) (o : ℕ)
    (fields : ∀ j : Fin L, |ω (o+j.val)|≤1) :
    ParentCollar.PullEstimate U (ball i r) (ball i n) (boxHam J Δ ω o L)
      (windowPullCost p k r n) (∑' m, windowPullFee p k r n J Δ m) := by
  intro X hx
  let Y := (Unitary.conjStarAlgAut ℂ (Op L) U).symm X
  let Z (j : ℕ) := localize (ball i j) Y
  let T := boxHam J Δ ω o L
  let C (V : Op L) := T*V-V*T
  let fee := windowPullFee p k r n J Δ
  have repr : Y = inEigenbasis (star U) X := by simp [Y,inEigenbasis]
  have yn : ‖Y‖ = ‖X‖ := repr ▸ norm_inEigenbasis (star U) X
  have iq : 0 < 1-Real.exp (-p.floor) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos p.floor_pos))
  have ha := p.allowance_nn k
  have err (j : ℕ) (nj : n≤j) : ‖Z j-Y‖ ≤ windowPullCost p k r j*‖Y‖ := by
    have h := ext.pull_window i r j (rn.trans nj)
      (fun l hl I hI near => (clear l hl I hI near).trans (Nat.sub_le_sub_right nj r)) X hx
    rw [norm_sub_rev,yn]
    change ‖Y-localize (ball i j) Y‖ ≤ _
    rw [repr]
    apply h.trans
    have hcard : ((ball i r).card:ℝ) ≤ 2*(r:ℝ)+1 := by exact_mod_cast MFI.card_ball_le i r
    unfold windowPullCost
    calc
      _ ≤ 8*‖X‖*p.allowance k*(2*(r:ℝ)+1)*
          (Real.exp (-p.floor)^(j-r)/(1-Real.exp (-p.floor))) := by gcongr
      _ = _ := by ring
  have step (m : ℕ) : ‖C (Z (n+m+1)-Z (n+m))‖ ≤ fee m*‖Y‖ := by
    have zs : MFI.SupportedOn (ball i (n+m+1)) (Z (n+m+1)-Z (n+m)) :=
      (MFI.supportedOn_localize _ _).sub ((MFI.supportedOn_localize _ _).mono (MFI.ball_subset_succ i (n+m)))
    have h := Interaction.physical_commutator_le J Δ ω o fields zs
    have d : ‖Z (n+m+1)-Z (n+m)‖ ≤
        (windowPullCost p k r (n+m)+windowPullCost p k r (n+m+1))*‖Y‖ := by
      have tr := norm_sub_le_norm_sub_add_norm_sub (Z (n+m+1)) Y (Z (n+m))
      rw [norm_sub_rev Y (Z (n+m))] at tr
      linarith only [tr,err (n+m) (by omega),err (n+m+1) (by omega)]
    have hcard : ((ball i (n+m+1)).card:ℝ) ≤ 2*((n:ℝ)+m)+3 := by
      have h := (Nat.cast_le (α := ℝ)).mpr (MFI.card_ball_le i (n+m+1))
      push_cast at h
      linarith
    refine h.trans ?_
    dsimp [fee,windowPullFee]
    calc
      _ ≤ 6*(1+2*|J|+|Δ|)*((2*((n:ℝ)+m)+3)*
          ((windowPullCost p k r (n+m)+windowPullCost p k r (n+m+1))*‖Y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcard d (norm_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring
  have walk (m : ℕ) : ‖C (Z (n+m)-Z n)‖ ≤ (∑ j ∈ Finset.range m, fee j)*‖Y‖ := by
    induction m with
    | zero => simp [C]
    | succ m ih =>
      have eq : C (Z (n+(m+1))-Z n)=C (Z (n+m+1)-Z (n+m))+C (Z (n+m)-Z n) := by
        simp only [← Nat.add_assoc]
        dsimp [C]; noncomm_ring
      rw [eq,Finset.sum_range_succ,add_mul]
      linarith only [norm_add_le (C (Z (n+m+1)-Z (n+m))) (C (Z (n+m)-Z n)),step m,ih]
  have all : ball i (n+L)=Finset.univ := by
    ext j
    have := i.isLt
    have := j.isLt
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    omega
  have zend : Z (n+L)=Y := by simp [Z,all,localize_univ]
  have done := walk L
  rw [zend] at done
  have eq : C (Z n-Y) = -C (Y-Z n) := by dsimp [C]; noncomm_ring
  refine ⟨Z n,MFI.supportedOn_localize _ _,err n le_rfl,?_⟩
  change ‖C (Z n-Y)‖ ≤ _
  rw [eq,norm_neg]
  exact done.trans (mul_le_mul_of_nonneg_right ((windowPullFee_summable p k r n rn J Δ).sum_le_tsum _
    (fun _ _ => by dsimp [fee,windowPullFee,windowPullCost]; positivity)) (norm_nonneg _))

/-- The existing historical hull ledger pays for the failure of a clear
pull collar at any label in the input window. -/
theorem law_bad_pull_collar {J Δ : ℝ} {p : Schedule} {k : ℕ} (x : ScaleClass J Δ p L k)
    (i : Fin L) (r d : ℕ) :
    law {ω | ∃ l ∈ ball i r, ¬ClearAt (paidHulls (x.layers ω)) l d} ≤
      ((ball i r).card:ℝ≥0∞)*ENNReal.ofReal (p.risk k*(p.weight d)^(-p.α)) := by
  let H := fun ω => paidHulls (x.layers ω)
  have hc : 1 ≤ p.weight d := Real.one_le_exp
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg d) p.ξ_pos.le) _)
  have sub : {ω | ∃ l ∈ ball i r, ¬ClearAt (H ω) l d} ⊆
      ⋃ l ∈ ball i r, hullEvent p H l (p.weight d) := by
    rintro ω ⟨l,hl,bad⟩
    unfold ClearAt at bad
    push Not at bad
    obtain ⟨I,hI,near,size⟩ := bad
    have weight : p.weight d ≤ p.weight (4*I.card) := Real.exp_le_exp.mpr
      (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg d) p.ξ_pos.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast size.le) p.ξ_pos.le) p.β_pos.le)
    have pos : 0<p.weight (4*I.card) := Real.exp_pos _
    exact Set.mem_iUnion₂.mpr ⟨l,hl,I,hI,near,weight.trans_lt (by linarith)⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le ..).trans ?_)
  calc
    _ ≤ ∑ _l ∈ ball i r, ENNReal.ofReal (p.risk k*(p.weight d)^(-p.α)) :=
      Finset.sum_le_sum fun l _ => x.hull_law l (p.weight d) hc
    _ = _ := by simp [nsmul_eq_mul]

/-- At a collar depth below the minimum active core length, a clear label
window has zero commutator with every reserved term. Paid cores from past
steps may still be near the window. -/
theorem reserved_commutes_at_clear_window {J Δ : ℝ} {p : Schedule} {k : ℕ}
    (x : ScaleClass J Δ p L k) (W : Region L) (d : ℕ) (short : d < 4*p.range k) :
    ∀ᵐ ω ∂law, (∀ l ∈ W, ClearAt (paidHulls (x.layers ω)) l d) →
      ∀ X, MFI.SupportedOn W X → Commute (x.C ω).total X := by
  filter_upwards [x.reserved,x.geometry] with ω reserved geom
  intro clear X hx
  have dis (I : Region L) (hI : I ∈ x.cores ω) : Disjoint I W := by
    apply Finset.disjoint_left.mpr
    intro l hl hW
    have size := clear l hW I (x.cores_paid ω hI) ⟨l,hl,by simp [ball]⟩
    exact short.not_ge ((Nat.mul_le_mul_left 4 (geom.large I hI)).trans size)
  unfold Interaction.total
  apply Commute.sum_left
  intro j _
  by_cases zero : (x.C ω).term j=0
  · rw [zero]; exact Commute.zero_left X
  · obtain ⟨I,hI,sub⟩ := reserved j zero
    exact commute_supported_disjoint ((x.C ω).supported j) hx ((dis I hI).mono_left sub)

end BoundedMBL.Multiscale
