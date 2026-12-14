import imbrie.ext.bounded_mbl.TransitionTail
import imbrie.ext.bounded_mbl.CutMerge

/-! # Repairing one enlarged parent collar using a local physical spacing test -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.ParentCollar

variable {L : ℕ}

/-- Physical localization of window transitions, including the commutator
error that enters the local level-spacing test. -/
def PullEstimate (P : unitaryGroup (Config L) ℂ) (W B : Finset (Fin L)) (H : Op L) (ε κ : ℝ) :=
  ∀ X, MFI.SupportedOn W X →
    let Y := (Unitary.conjStarAlgAut ℂ (Op L) P).symm X
    ∃ Z, MFI.SupportedOn B Z ∧ ‖Z-Y‖ ≤ ε*‖Y‖ ∧ ‖H*(Z-Y)-(Z-Y)*H‖ ≤ κ*‖Y‖

theorem PullEstimate.window {P S : unitaryGroup (Config L) ℂ} {F W B : Finset (Fin L)}
    {H : Op L} {ε κ : ℝ} (pull : PullEstimate P W B H ε κ) (ctrl : ControlledOn F W S.val) :
    PullEstimate (S*P) W B H ε κ := by
  intro X hx
  let f := Unitary.conjStarAlgAut ℂ (Op L) S
  have sx : MFI.SupportedOn W (f.symm X) := by
    rw [show f.symm X=inEigenbasis (star S) X by simp [f,inEigenbasis]]
    apply supported_conjugate (W := W) (S := star S) _ hx (Or.inl (Finset.Subset.refl _))
    exact ctrl.star.support
  have h := pull (f.symm X) sx
  simpa only [f,Unitary.conjStarAlgAut_symm_apply,Submonoid.coe_mul,star_mul,Matrix.mul_assoc] using h

private theorem diag_contraction (X : Op L) : ‖diagonal X.diag‖ ≤ ‖X‖ := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun s => entry_le_norm X s s)

/-- An earlier diagonal approximation bounds the off-diagonal part of a
finer approximation. Extensive diagonal spectator energies cancel. -/
private theorem shell_offdiag (X A D B : Op L) (hd : D.IsDiag) (hb : B.IsDiag)
    {η v : ℝ} (old : ‖X-D‖ ≤ η) (fine : ‖X-(A+B)‖ ≤ v) :
    ‖A-diagonal A.diag‖ ≤ 2*(η+v) := by
  let R := A+B-D
  have small : ‖R‖ ≤ η+v := by
    have tr := norm_sub_le_norm_sub_add_norm_sub (A+B) X D
    rw [norm_sub_rev (A+B) X] at tr
    linarith
  have eq : A-diagonal A.diag=R-diagonal R.diag := by
    ext s t
    by_cases st : s=t
    · subst t; simp [Matrix.diag]
    · simp [R,st,diagonal_apply_ne,hd st,hb st]
  rw [eq]
  linarith only [norm_sub_le R (diagonal R.diag),diag_contraction R,small]

/-- Start from a diagonal trial in the current frame, with error η. The
wider trial consists of a controlled window operator A and a diagonal h
constant under its flips, with error v. A gap on the physical comparison
interval gives a local near-identity gate attaining the finer error v. -/
theorem local_shell {J Δ g : ℝ} {ω : Disorder} {o p : ℕ} (i : Fin L)
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    (P : unitaryGroup (Config L) ℂ) (w : ℕ) {F : Finset (Fin L)} (sub : F ⊆ ball i w)
    {A D : Op L} (ctrl : ControlledOn F (ball i w) A) (herm : A.IsHermitian) (diag : D.IsDiag)
    (h : Config L → ℝ) (spectator : ∀ s t, (∀ j ∉ F, s j=t j) → h s=h t)
    {η v ε κ d : ℝ} (old : ‖inEigenbasis P (boxHam J Δ ω o L)-D‖ ≤ η)
    (fine : ‖inEigenbasis P (boxHam J Δ ω o L)-(A+diagonal (fun s => (h s:ℂ)))‖ ≤ v)
    (he : 0 ≤ ε)
    (pull : PullEstimate P (ball i w) (ball i p) (boxHam J Δ ω o L) ε κ)
    (hd : 0 < d) (margin : d ≤ (g*(1-ε-Real.sqrt (ε*(2+ε)))-4*κ)/4-2*(v+2*(η+v)))
    (size : 8*(2*(η+v)) ≤ d) :
    ∃ (S : unitaryGroup (Config L) ℂ) (D' : Op L), ControlledOn F (ball i w) S.val ∧
      D'.IsDiag ∧ ‖S.val-1‖ ≤ 8*(2*(η+v))/d ∧
      ‖inEigenbasis (S*P) (boxHam J Δ ω o L)-D'‖ ≤ v := by
  let W := ball i w
  let H := boxHam J Δ ω o L
  let X := inEigenbasis P H
  let B := diagonal (fun s => (h s:ℂ))
  let Y := A+B
  let T := A-diagonal A.diag
  let e (s : Config L) := (A s s).re+h s
  let E := diagonal (fun s => (e s:ℂ))
  have form : E+T=Y := by
    have eq : E=diagonal A.diag+B := by
      dsimp only [B]
      rw [diagonal_add]
      exact congrArg diagonal (funext fun s => by
        change (((A s s).re+h s:ℝ):ℂ) = _
        exact (Complex.ofReal_add ..).trans (congrArg (fun z : ℂ => z+(h s:ℂ)) (herm.coe_re_apply_self s)))
    rw [eq]; dsimp only [T,Y]; abel
  have fix := WeakLink.localize_eq_of_commute A W (fun j hj Q => (ctrl.support j hj Q).symm)
  have loc : LocalEnergyDifferences e F W := by
    intro s t outside z
    have fixed (u : Config L) : A u u=A (splice W u z) (splice W u z) := by
      apply fixed_apply_congr fix <;> intros <;> simp_all [splice]
    have sp : ∀ j ∉ F, splice W s z j=splice W t z j := by
      intro j hj; simp [splice,outside j hj]
    dsimp only [e]
    rw [fixed s,fixed t,spectator s t outside,spectator _ _ sp]
    ring
  have normT : ‖T‖ ≤ 2*(η+v) := shell_offdiag X A D B diag (isDiag_diagonal _) old fine
  let R := X-E
  have nr : ‖R‖ ≤ v+2*(η+v) := by
    have eq : R=(X-Y)+T := by rw [← form]; dsimp only [R]; abel
    rw [eq]; exact (norm_add_le ..).trans (add_le_add fine normT)
  have gaps (s t : Config L) (ne : s≠t) (out : ∀ j ∉ F, s j=t j) : d ≤ |e s-e t| := by
    let regions := fun _ : Unit => (Finset.univ : Finset (Fin L))
    have supp : ∀ k, MFI.SupportedOn (regions k) R := fun _ _ hj => (hj (Finset.mem_univ _)).elim
    have sum : X=E+∑ _k : Unit,R := by simp [R]
    have sep := box.dressed_transition_gap_tail i hg P (e := e) sub (η := 0) le_rfl
      (fun s t ho z => by rw [loc s t ho z,sub_self,abs_zero]) he (fun X hx _ => pull X hx) regions supp sum ne out
    have count : (∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (regions k) W), ‖R‖) ≤ ‖R‖ := by
      simpa using (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter (fun k => ¬Disjoint (regions k) W))
        (f := fun _ : Unit => ‖R‖) (fun _ => norm_nonneg _))
    change _-0-2*(∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (regions k) W), ‖R‖) ≤ _ at sep
    linarith only [sep,nr,count,margin]
  have tCtrl : ControlledOn F W T := by
    apply ctrl.sub
    refine ⟨flipsIn_diagonal _ _,?_⟩
    intro j hj Q
    ext s t
    rw [mul_diagonal,diagonal_mul]
    by_cases same : ∀ k, k≠j → s k=t k
    · have on (k) (hk : k ∈ W) := same k (fun eq => hj (eq ▸ hk))
      have e : A.diag s=A.diag t := fixed_apply_congr fix on on (fun _ _ => rfl) (fun _ _ => rfl)
      rw [e,mul_comm]
    · simp [siteOp,same]
  have th : T.IsHermitian := herm.sub (isHermitian_diagonal_of_self_adjoint _ (funext fun s => herm.apply s s))
  obtain ⟨c,b,ha,hm⟩ := exists_block (i.val-w) (min L (i.val+w+1)-(i.val-w))
    (by have := i.isLt; omega) (by omega : _ ≤ L)
  have reg : HeavyTail.blockSites c b = W := by
    ext x
    simp only [W,HeavyTail.blockSites,ball,Finset.mem_filter,Finset.mem_univ,true_and,HeavyTail.index_eq_iff,ha,hm]
    have := x.isLt; omega
  rw [← reg] at loc tCtrl
  obtain ⟨S,cs,di,near⟩ := loc.rotate_controlled_uniform c b tCtrl th hd normT size (fun s t hn ho _ => gaps s t hn ho)
  have dy : (inEigenbasis S Y).IsDiag := form ▸ di
  refine ⟨S,inEigenbasis S Y,by simpa only [reg] using cs,dy,near,?_⟩
  change ‖inEigenbasis (S*P) H-inEigenbasis S Y‖ ≤ v
  rw [show inEigenbasis (S*P) H=inEigenbasis S X by simp [X,inEigenbasis,Matrix.mul_assoc],
    ← inEigenbasis_sub,norm_inEigenbasis]
  exact fine

/-- For the physical edge the finer trial is the cut approximant itself.
The old gate may be arbitrarily large inside its collar. The comparison
test and the transition estimate refer to a local box and the incoming
child frame, independently of the choice of that gate. -/
theorem physical_shell {J Δ g : ℝ} {ω : Disorder} {o p : ℕ} (i : Fin L)
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    (U S : unitaryGroup (Config L) ℂ) (s : ℕ)
    (prev : ControlledOn (ball i s) (ball i (6*s)) S.val)
    (child : (inEigenbasis U (boxHam J Δ ω o L-cutBond J Δ i)).IsDiag)
    {w : ℕ → ℝ} {K M u : ℝ} (setup : Weighted.Setup U i w K M) (hu : 0 < u) (uw : u ≤ w 2)
    (fields : ∀ j, |ω j| ≤ 1) {D : Op L} (diag : D.IsDiag) {η ε κ d : ℝ}
    (old : ‖inEigenbasis (S*U) (boxHam J Δ ω o L)-D‖ ≤ η) (he : 0 ≤ ε)
    (pull : PullEstimate U (ball i (6*s)) (ball i p) (boxHam J Δ ω o L) ε κ) (hd : 0 < d) :
    let v := if L ≤ s then 0 else cutError (2*|J|+|Δ|) K M u w s
    d ≤ (g*(1-ε-Real.sqrt (ε*(2+ε)))-4*κ)/4-2*(v+2*(η+v)) →
    8*(2*(η+v)) ≤ d →
    ∃ (T : unitaryGroup (Config L) ℂ) (D' : Op L), ControlledOn (ball i s) (ball i (6*s)) T.val ∧
      D'.IsDiag ∧ ‖T.val-1‖ ≤ 8*(2*(η+v))/d ∧
      ‖inEigenbasis (T*(S*U)) (boxHam J Δ ω o L)-D'‖ ≤ v := by
  intro v margin size
  let H := boxHam J Δ ω o L
  let D₀ := inEigenbasis U (H-cutBond J Δ i)
  let B := inEigenbasis U (cutBond J Δ i)
  let F := ball i s
  let W := ball i (6*s)
  let A := localize W D₀ + localize F B
  let Z := localize Fᶜ (D₀-localize W D₀)
  have sub : F ⊆ W := by intro j hj; simp [F,W,ball] at hj ⊢; omega
  have dh := isHermitian_inEigenbasis (U := U) ((boxHam_isHermitian J Δ ω o L).sub (cutBond_isHermitian J Δ i))
  have bh := isHermitian_inEigenbasis (U := U) (cutBond_isHermitian J Δ i)
  have ah : A.IsHermitian := (MBL.IsHermitian.localize dh W).add (MBL.IsHermitian.localize bh F)
  have zd : Z.IsDiag := isDiag_localize (child.sub (isDiag_localize child W)) _
  have zh : Z.IsHermitian := MBL.IsHermitian.localize (dh.sub (MBL.IsHermitian.localize dh W)) _
  let h (x : Config L) := (Z x x).re
  have ze : diagonal (fun x => (h x:ℂ))=Z :=
    (congrArg diagonal (funext fun x => zh.coe_re_apply_self x)).trans zd.diagonal_diag
  have spec (x y : Config L) (out : ∀ j ∉ F, x j=y j) : h x=h y := by
    have on (j) (hj : j ∈ Fᶜ) := out j (Finset.mem_compl.mp hj)
    exact congrArg Complex.re (fixed_apply_congr (localize_idem Fᶜ _) on on (fun _ _ => rfl) (fun _ _ => rfl))
  have ac : ControlledOn F W A := by
    refine ⟨?_,fun j hj Q => (MFI.supportedOn_localize W D₀ j hj Q).add_right
      ((MFI.supportedOn_localize F B).mono sub j hj Q)⟩
    have dz := isDiag_localize child W
    exact (dz.diagonal_diag ▸ flipsIn_diagonal F _).add (fun _ _ ⟨_,out,ne⟩ =>
      fixed_apply_eq_zero (localize_idem F B) out ne)
  have rotated : ControlledOn F W (inEigenbasis S A) := by
    change ControlledOn F W S.val at prev
    simpa only [inEigenbasis,Finset.union_self] using (prev.mul ac).mul prev.star
  have stable : inEigenbasis S Z=Z := by
    rw [inEigenbasis,(commute_spectator_energy child prev.flips (W := W)).eq,Matrix.mul_assoc,
      show S.val*star S.val=1 from Unitary.coe_mul_star_self S,mul_one]
  have fine : ‖inEigenbasis U H-(A+Z)‖ ≤ v := by
    by_cases full : L ≤ s
    · have all (n : ℕ) (hn : L ≤ n) : ball i n=Finset.univ := by
        ext j; have := j.isLt; have := i.isLt; simp [ball]; omega
      simp only [v,ite_eq_left full,A,Z,F,W,all s full,all (6*s) (by omega),localize_univ,
        sub_self,localize_zero,add_zero,D₀,B,inEigenbasis_sub,sub_add_cancel]
      simp
    · dsimp only [v]
      rw [ite_eq_right full]
      exact box_cut_residual_le J Δ ω o i fields setup hu uw s
  have calcFine : ‖inEigenbasis (S*U) H-(inEigenbasis S A+diagonal (fun x => (h x:ℂ)))‖ ≤ v := by
    rw [ze,← stable]
    have eq : inEigenbasis S (A+Z)=inEigenbasis S A+inEigenbasis S Z := by simp [inEigenbasis,mul_add,add_mul]
    rw [← eq,show inEigenbasis (S*U) H=inEigenbasis S (inEigenbasis U H) by simp [inEigenbasis,Matrix.mul_assoc],
      ← inEigenbasis_sub,norm_inEigenbasis]
    exact fine
  exact local_shell i box hg (S*U) (6*s) sub rotated (isHermitian_inEigenbasis ah) diag h spec
    old calcFine he (pull.window prev) hd margin size

/-- Sum of the inverse single-site estimates over physical sites outside
radius n, for an arbitrary input operator on the radius-r label window. -/
def pullPrice (i : Fin L) (r n : ℕ) (w : ℕ → ℝ) (K M u : ℝ) : ℝ :=
  ∑ j ∈ (ball i n)ᶜ, 2*(4*M*K*(w (depth i j r))^30/(u^31*w (Nat.dist j i)))

def commPrice (i : Fin L) (p : ℕ) (J Δ : ℝ) (cost : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico p (max L p),
    6*(1+2*|J|+|Δ|)*((ball i (n+1)).card:ℝ)*(cost n+cost (n+1))

/-- For exponential incoming weights the norm cost is independent of
volume. At r=6s and n=8s the net power of θ is 52s-1. -/
theorem geometric_pull_price (i : Fin L) (r n : ℕ) (rn : r ≤ n) {θ K M u : ℝ}
    (pos : 0 < θ) (small : θ < 1) (hk : 0 ≤ K) (hm : 0 ≤ M) (hu : 0 < u) :
    pullPrice i r n (fun k => θ^k) K M u ≤
      (8*M*K/(u^31*θ^(r+1))) * (2*((θ^29)^(n-r)/(1-θ^29))) := by
  let C := 8*M*K/(u^31*θ^(r+1))
  have cn : 0 ≤ C := by dsimp [C]; positivity
  have eq (j : Fin L) (out : j ∈ (ball i n)ᶜ) :
      2*(4*M*K*(θ^(depth i j r))^30/(u^31*θ^(Nat.dist j i)))=C*(θ^29)^(depth i j r) := by
    have hj := Finset.mem_compl.mp out
    have dist : Nat.dist j i=(depth i j r)+(r+1) := by
      rw [Nat.dist_comm]; unfold depth; simp [ball] at hj; unfold Nat.dist; omega
    rw [dist,pow_add]
    dsimp only [C]
    rw [← pow_mul θ 29 (depth i j r),Nat.mul_comm 29 (depth i j r),pow_mul]
    field_simp [pos.ne',hu.ne']
    ring
  unfold pullPrice
  rw [Finset.sum_congr rfl eq,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_depth_pow_le i rn (pow_nonneg pos.le _)
    (pow_lt_one₀ pos.le small (by decide : 29 ≠ 0))) cn

/-- The child locality hypothesis used for the physical cut trial
supplies both local comparison errors. The commutator is summed on
successive physical shells, so each term pays for its own support only. -/
theorem pull_of_child {J Δ : ℝ} {ω : Disorder} {o : ℕ} (i : Fin L)
    (U : unitaryGroup (Config L) ℂ) {w : ℕ → ℝ} {K M u : ℝ} (setup : Weighted.Setup U i w K M)
    (hu : 0 < u) (uw : u ≤ w 1) (fields : ∀ j, |ω j|≤1) (r p : ℕ) (rp : r ≤ p) :
    let cost := fun n => pullPrice i r n w K M u
    PullEstimate U (ball i r) (ball i p) (boxHam J Δ ω o L) (cost p) (commPrice i p J Δ cost) := by
  intro cost X supp
  let Y := (Unitary.conjStarAlgAut ℂ (Op L) U).symm X
  let Z (n : ℕ) := localize (ball i n) Y
  let H := boxHam J Δ ω o L
  have repr : Y=inEigenbasis (star U) X := by simp [Y,inEigenbasis]
  have yn : ‖Y‖=‖X‖ := repr ▸ norm_inEigenbasis (star U) X
  have fix := WeakLink.localize_eq_of_commute X (ball i r) (fun j hj Q => (supp j hj Q).symm)
  have err (n : ℕ) (rn : r ≤ n) : ‖Z n-Y‖ ≤ cost n*‖Y‖ := by
    let f (j : Fin L) := 2*(4*M*K*(w (depth i j r))^30/(u^31*w (Nat.dist j i)))
    have est := observableTail_le_sum' (star U) i n (fun j => f j*‖X‖) X (by
      intro j out b
      have sep : depth i j r+r < Nat.dist i j := by
        simp [ball] at out; unfold depth Nat.dist; omega
      have bound := norm_bracket_lbit_le' (star U) i j b sep fix
      have t := setup.site_tail hu uw j b (depth i j r)
      rw [observableTail_siteOp] at t
      exact bound.trans ((mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2*‖X‖)).trans_eq (by dsimp [f]; ring)))
    rw [← Finset.sum_mul] at est
    rw [norm_sub_rev,yn]
    change ‖Y-localize (ball i n) Y‖ ≤ _
    rw [repr]
    exact est
  let coeff := 6*(1+2*|J|+|Δ|)
  let fee (n : ℕ) := coeff*((ball i (n+1)).card:ℝ)*(cost n+cost (n+1))
  let C (A : Op L) := H*A-A*H
  have step (n : ℕ) (hn : p ≤ n) : ‖C (Z (n+1)-Z n)‖ ≤ fee n*‖Y‖ := by
    have sub : ball i n ⊆ ball i (n+1) := by intro j hj; simp [ball] at hj ⊢; omega
    have sz : MFI.SupportedOn (ball i (n+1)) (Z (n+1)-Z n) :=
      (MFI.supportedOn_localize _ _).sub ((MFI.supportedOn_localize _ _).mono sub)
    have bound := Interaction.physical_commutator_le J Δ ω o (fun k => fields _) sz
    have tr := norm_sub_le_norm_sub_add_norm_sub (Z (n+1)) Y (Z n)
    rw [norm_sub_rev Y (Z n)] at tr
    have sh : ‖Z (n+1)-Z n‖ ≤ (cost n+cost (n+1))*‖Y‖ := by
      linarith only [tr,err n (rp.trans hn),err (n+1) (by omega)]
    exact bound.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sh (Nat.cast_nonneg _))
      (by dsimp [coeff]; positivity : 0 ≤ coeff)).trans_eq (by dsimp [fee]; ring))
  have walk (n : ℕ) (hn : p ≤ n) : ‖C (Z n-Z p)‖ ≤ (∑ k ∈ Finset.Ico p n, fee k)*‖Y‖ := by
    induction n,hn using Nat.le_induction with
    | base => simp [C]
    | succ n hn ih =>
      have eq : C (Z (n+1)-Z p)=C (Z (n+1)-Z n)+C (Z n-Z p) := by dsimp [C]; noncomm_ring
      rw [eq,Finset.sum_Ico_succ_top hn,add_mul]
      linarith only [norm_add_le (C (Z (n+1)-Z n)) (C (Z n-Z p)),step n hn,ih]
  have all : ball i (max L p)=Finset.univ := by
    ext j; have := j.isLt; have := i.isLt; simp [ball]; omega
  have zend : Z (max L p)=Y := by simp [Z,all,localize_univ]
  refine ⟨Z p,MFI.supportedOn_localize _ _,err p rp,?_⟩
  have done := walk (max L p) (le_max_right ..)
  rw [zend] at done
  have eq : C (Z p-Y) = -C (Y-Z p) := by dsimp [C]; noncomm_ring
  change ‖C (Z p-Y)‖ ≤ _
  rw [eq,norm_neg]
  exact done

/-- Exact parent diagonalization by enlarging one collar, using physical
gap tests at the prescribed comparison radii. The approximating gates for
all smaller windows describe the same final eigenframe. -/
theorem merge_passing_shells {J Δ : ℝ} {ω : Disorder} {o : ℕ} (i : Fin L)
    (U : unitaryGroup (Config L) ℂ) {w : ℕ → ℝ} {K M u : ℝ} (setup : Weighted.Setup U i w K M)
    (hu : 0 < u) (uw : u ≤ w 2) (fields : ∀ j, |ω j|≤1)
    (child : (inEigenbasis U (boxHam J Δ ω o L-cutBond J Δ i)).IsDiag)
    (radius : ℕ → ℕ) (N : ℕ) (grows : ∀ n < N, radius n ≤ radius (n+1))
    (nonempty : 0<N) (finish : L ≤ radius N)
    (p : ℕ → ℕ) (g d : ℕ → ℝ) :
    let err (n : ℕ) := if 0<n ∧ L ≤ radius n then 0 else cutError (2*|J|+|Δ|) K M u w (radius n)
    let price (n : ℕ) := 8*(2*(err n+err (n+1)))/d n
    (∀ n < N, let s := radius (n+1)
      let cost := fun k => pullPrice i (6*s) k w K M u
      let ε := cost (p n)
      let κ := commPrice i (p n) J Δ cost
      6*s ≤ p n ∧ 0 < g n ∧ BoxSep J Δ ω (o+residualStart i (p n)) (residualLength i (p n)) (g n) ∧
      0 < d n ∧ d n ≤ (g n*(1-ε-Real.sqrt (ε*(2+ε)))-4*κ)/4-2*(err (n+1)+2*(err n+err (n+1))) ∧
      8*(2*(err n+err (n+1))) ≤ d n) →
    ∃ S : ℕ → unitaryGroup (Config L) ℂ,
      (inEigenbasis (S N*U) (boxHam J Δ ω o L)).IsDiag ∧
      (∀ k ≤ N, ControlledOn (ball i (radius k)) (ball i (6*radius k)) (S k).val) ∧
      ∀ k < N, ‖(S (k+1)).val-(S k).val‖ ≤ price k := by
  intro err price tests
  let H := boxHam J Δ ω o L
  let C (n : ℕ) (S : unitaryGroup (Config L) ℂ) := ControlledOn (ball i (radius n)) (ball i (6*radius n)) S.val
  have walk (n : ℕ) (hn : n ≤ N) :
      ∃ (B : ℕ → unitaryGroup (Config L) ℂ) (D : Op L), D.IsDiag ∧
        ‖inEigenbasis (B n*U) H-D‖ ≤ err n ∧ (∀ k ≤ n, C k (B k)) ∧
        ∀ k < n, ‖(B (k+1)).val-(B k).val‖ ≤ price k := by
    induction n with
    | zero =>
      obtain ⟨S,e,ctrl,near⟩ := cut_trial_basis fields setup hu uw child (radius 0)
      refine ⟨fun _ => S,_,isDiag_diagonal _,by simpa [err,H] using near,?_,by omega⟩
      intro k hk
      obtain rfl : k=0 := by omega
      exact ctrl
    | succ n ih =>
      obtain ⟨B,D,diag,old,previous,changes⟩ := ih (by omega)
      let S := B n
      have cs : C n S := previous n le_rfl
      have inc := grows n (by omega)
      obtain ⟨rp,hg,gap,hd,margin,small⟩ := tests n (by omega)
      let s := radius (n+1)
      have mono (a b : ℕ) (h : a ≤ b) : ball i a ⊆ ball i b := by
        intro j hj; simp [ball] at hj ⊢; omega
      have prev : ControlledOn (ball i s) (ball i (6*s)) S.val := by
        apply ControlledOn.mono cs <;> apply mono <;> dsimp only [s] <;> omega
      let cost := fun k => pullPrice i (6*s) k w K M u
      have hh : 0 ≤ cost (p n) := by
        have k0 := setup.weight.one_le_S
        have m0 := setup.one_le_m
        exact Finset.sum_nonneg (fun j _ => mul_nonneg (by norm_num)
          (div_nonneg (mul_nonneg (by positivity) (pow_nonneg (setup.weight.pos _).le _))
            (mul_nonneg (pow_nonneg hu.le _) (setup.weight.pos _).le)))
      have pull := pull_of_child (J := J) (Δ := Δ) (o := o) i U setup hu
        (uw.trans (setup.weight.anti (by decide : 1≤2))) fields (6*s) (p n) rp
      have shell := physical_shell i gap hg U S s prev child setup hu uw fields diag old hh pull hd
      have e : err (n+1)=(if L ≤ s then 0 else cutError (2*|J|+|Δ|) K M u w s) := by simp [err,s]
      dsimp only at shell
      rw [← e] at shell
      obtain ⟨T,D',tc,dd,mv,res⟩ := shell margin small
      have next : C (n+1) (T*S) := by
        simpa only [C,← show s=radius (n+1) from rfl,Finset.union_self,Submonoid.coe_mul] using tc.mul prev
      have step : ‖(T*S).val-S.val‖ ≤ price n := by
        change ‖T.val*S.val-S.val‖ ≤ _
        rw [show T.val*S.val-S.val=(T.val-1)*S.val by rw [sub_mul,one_mul],CStarRing.norm_mul_coe_unitary]
        exact mv
      let B' (k : ℕ) := if k=n+1 then T*S else B k
      refine ⟨B',D',dd,by simpa only [B',ite_eq_left rfl,mul_assoc] using res,?_,?_⟩
      · intro k hk
        by_cases eq : k=n+1
        · subst k; simpa [B'] using next
        · simpa [B',eq] using previous k (by omega)
      · intro k hk
        by_cases eq : k=n
        · subst k; simpa [B',S] using step
        · have h₁ : k+1 ≠ n+1 := by omega
          have h₂ : k ≠ n+1 := by omega
          simpa only [B',ite_eq_right h₁,ite_eq_right h₂] using changes k (by omega)
  obtain ⟨B,D,diag,res,ctrl,changes⟩ := walk N le_rfl
  have zero : err N=0 := ite_eq_left ⟨nonempty,finish⟩
  rw [zero,norm_le_zero_iff,sub_eq_zero] at res
  exact ⟨B,res ▸ diag,ctrl,changes⟩

/-- Consecutive passing shells give exterior Pauli estimates for the same exact parent. -/
theorem merge_local_shells {J Δ : ℝ} {ω : Disorder} {o : ℕ} (i : Fin L)
    (U : unitaryGroup (Config L) ℂ) {w : ℕ → ℝ} {K M u : ℝ} (setup : Weighted.Setup U i w K M)
    (hu : 0 < u) (uw : u ≤ w 2) (fields : ∀ j, |ω j|≤1)
    (child : (inEigenbasis U (boxHam J Δ ω o L-cutBond J Δ i)).IsDiag)
    (start N : ℕ) (nonempty : 0<N) (finish : L ≤ start+N)
    (p : ℕ → ℕ) (g d : ℕ → ℝ) :
    let radius (n : ℕ) := start+n
    let err (n : ℕ) := if 0<n ∧ L ≤ radius n then 0 else cutError (2*|J|+|Δ|) K M u w (radius n)
    let price (n : ℕ) := 8*(2*(err n+err (n+1)))/d n
    (∀ n < N, let s := radius (n+1)
      let cost := fun k => pullPrice i (6*s) k w K M u
      let ε := cost (p n)
      let κ := commPrice i (p n) J Δ cost
      6*s ≤ p n ∧ 0 < g n ∧ BoxSep J Δ ω (o+residualStart i (p n)) (residualLength i (p n)) (g n) ∧
      0 < d n ∧ d n ≤ (g n*(1-ε-Real.sqrt (ε*(2+ε)))-4*κ)/4-2*(err (n+1)+2*(err n+err (n+1))) ∧
      8*(2*(err n+err (n+1))) ≤ d n) →
    ∃ V : unitaryGroup (Config L) ℂ, (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧
      ∀ k ≤ N, ∃ S : unitaryGroup (Config L) ℂ, ControlledOn (ball i (radius k)) (ball i (6*radius k)) S.val ∧
        ‖V.val-(S*U).val‖ ≤ ∑ m ∈ Finset.Ico k N, price m ∧
        ∀ j ∉ ball i (6*radius k), ∀ b : Fin 3,
          ‖lbit V j b-lbit U j b‖ ≤ 2*∑ m ∈ Finset.Ico k N, price m := by
  intro radius err price tests
  obtain ⟨S,diag,ctrl,changes⟩ := merge_passing_shells i U setup hu uw fields child radius N
    (fun n _ => by dsimp [radius]; omega) nonempty finish p g d tests
  let A := S N
  refine ⟨A*U,diag,?_⟩
  intro k hk
  let B := S k
  have bc : ControlledOn (ball i (radius k)) (ball i (6*radius k)) B.val := ctrl k hk
  have near : ‖A.val-B.val‖ ≤ ∑ m ∈ Finset.Ico k N, price m := by
    have walk (n : ℕ) (kn : k ≤ n) (hn : n ≤ N) :
        ‖(S n).val-B.val‖ ≤ ∑ m ∈ Finset.Ico k n, price m := by
      induction n,kn using Nat.le_induction with
      | base => simp [B]
      | succ n kn ih =>
        rw [Finset.sum_Ico_succ_top kn]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (S n).val _).trans
          (by linarith only [ih (by omega), changes n (by omega)])
    exact walk N hk le_rfl
  have dist : ‖(A*U).val-(B*U).val‖ ≤ ∑ m ∈ Finset.Ico k N, price m := by
    change ‖A.val*U.val-B.val*U.val‖ ≤ _
    rwa [← sub_mul,CStarRing.norm_mul_coe_unitary]
  refine ⟨B,bc,dist,?_⟩
  intro j out b
  have unchanged : lbit (B*U) j b=lbit U j b := by
    have comm := (bc.support j out (pauli b)).eq
    simp only [lbit,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (siteOp j (pauli b)),comm]
    simp only [← Matrix.mul_assoc,show star B.val*B.val=1 from Unitary.coe_star_mul_self B,Matrix.mul_one]
  exact unchanged ▸ (WeakLink.norm_lbit_sub_le (A*U) (B*U) j b).trans (by linarith only [dist])

/-- A site inside a rotated window has a physical tail estimate as soon
as the target ball contains the physical localization of that window. -/
theorem inside_parent_tail {U S V : unitaryGroup (Config L) ℂ} {F W B : Finset (Fin L)}
    {H : Op L} {ε κ : ℝ} (he : 0 ≤ ε) (pull : PullEstimate U W B H ε κ)
    (ctrl : ControlledOn F W S.val) (j : Fin L) (inside : j ∈ W) (a : Fin 3)
    (r : ℕ) (contains : B ⊆ ball j r) :
    tail V j a r ≤ 2*ε+4*‖V.val-(S*U).val‖ := by
  let X := lbit S j a
  have site : MFI.SupportedOn W (siteOp j (pauli a)) :=
    fun k hk Q => Anderson.siteOp_commute (show k ≠ j from fun h => hk (h.symm ▸ inside)) Q _
  have sx : MFI.SupportedOn W X := by
    have eq : X=inEigenbasis (star S) (siteOp j (pauli a)) := by simp [X,lbit,inEigenbasis]
    rw [eq]; apply supported_conjugate (W := W) (S := star S) _ site (Or.inl (Finset.Subset.refl _))
    exact ctrl.star.support
  obtain ⟨Z,zs,near,_⟩ := pull X sx
  let Y := lbit (S*U) j a
  have eq : (Unitary.conjStarAlgAut ℂ (Op L) U).symm X=Y := by
    simp [Y,X,lbit,Matrix.mul_assoc]
  rw [eq,norm_sub_rev] at near
  have fix := WeakLink.localize_eq_of_commute Z (ball j r) (fun k hk Q => (zs.mono contains k hk Q).symm)
  have diff : Y-localize (ball j r) Y=Y-Z-localize (ball j r) (Y-Z) := by rw [Anderson.localize_sub,fix]; abel
  have b := (WeakLink.norm_sub_localize_le (ball j r) (Y-Z)).trans (mul_le_mul_of_nonneg_left
    (near.trans (mul_le_of_le_one_right he (WeakLink.norm_lbit_le_one ..))) (by norm_num : (0:ℝ) ≤ 2))
  have ytail : tail (S*U) j a r ≤ 2*ε := by rw [tail,MFI.opNorm_eq]; exact diff ▸ b
  exact (WeakLink.tail_le_tail_add V (S*U) j a r).trans (add_le_add ytail le_rfl)

/-- Original-law price of all physical comparison boxes at one prescribed
cut. At shell s the physical radius is 8s and the interval has at most
16s+3 sites, including the open-boundary clipping. -/
theorem shell_gap_failure {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (o : ℕ) (i : Fin L) (R : ℕ)
    {g t : ℝ} (hg : 0 < g) (ht : 0 < t) (room : t^ν*(max 1 |C|)^16 < 1) :
    let A := max 1 |C|
    let q := t^ν*A^16
    law {ω | ∃ s ≥ R, ¬BoxSep J Δ ω (o+residualStart i (8*s)) (residualLength i (8*s)) (g*t^s)} ≤
      ENNReal.ofReal (g^ν*A^3*q^R*(1-q)⁻¹) := by
  intro A q
  let E (k : ℕ) := {ω | ¬BoxSep J Δ ω (o+residualStart i (8*(R+k))) (residualLength i (8*(R+k))) (g*t^(R+k))}
  have cover : {ω | ∃ s ≥ R, ¬BoxSep J Δ ω (o+residualStart i (8*s)) (residualLength i (8*s)) (g*t^s)}
      ⊆ ⋃ k, E k := by
    rintro ω ⟨s,ge,bad⟩
    exact Set.mem_iUnion.mpr ⟨s-R,by simpa [E,Nat.add_sub_of_le ge] using bad⟩
  have one : 1 ≤ A := le_max_left ..
  have an := zero_le_one.trans one
  have qn : 0 ≤ q := mul_nonneg (Real.rpow_nonneg ht.le _) (pow_nonneg an _)
  let D := g^ν*A^3*q^R
  have dn : 0 ≤ D := mul_nonneg (mul_nonneg (Real.rpow_nonneg hg.le _) (pow_nonneg an _)) (pow_nonneg qn _)
  have each (k : ℕ) : law (E k) ≤ ENNReal.ofReal (D*q^k) := by
    let s := R+k
    let N := residualLength i (8*s)
    apply (lla _ N (g*t^s) (by positivity)).trans
    apply ENNReal.ofReal_le_ofReal
    have len : N ≤ 3+16*s := by dsimp [N,residualLength,residualStart]; omega
    have vol : C^N ≤ A^(3+16*s) := calc
      _ ≤ |C|^N := by simpa only [abs_pow] using le_abs_self (C^N)
      _ ≤ A^N := pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _
      _ ≤ _ := pow_le_pow_right₀ one len
    refine (mul_le_mul_of_nonneg_left vol (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
    have power : (t^s)^ν=(t^ν)^s := by
      rw [← Real.rpow_natCast_mul ht.le,mul_comm (s:ℝ),Real.rpow_mul_natCast ht.le]
    rw [Real.mul_rpow hg.le (pow_nonneg ht.le _),power,pow_add A 3 (16*s),pow_mul A 16 s,
      show D*q^k=g^ν*A^3*q^s by dsimp only [D,s]; rw [mul_assoc,← pow_add]]
    dsimp only [q]; rw [mul_pow]; ring
  exact (MeasureTheory.measure_mono cover).trans ((MeasureTheory.measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum each).trans_eq (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg dn (pow_nonneg qn k))
        ((summable_geometric_of_lt_one qn room).mul_left D),tsum_mul_left,tsum_geometric_of_lt_one qn room])))

end BoundedMBL.ParentCollar
