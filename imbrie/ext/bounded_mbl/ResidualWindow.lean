import imbrie.ext.bounded_mbl.SweepObservables

/-! # Local rotation of a first-sweep remainder using a physical box gap -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Compressing a supported operator to a physical block preserves
its action, its flip constraints, and its operator norm bound. -/
theorem compress_operator_with_flips (c : Composition L) (b : Fin c.length) {F Y : Finset (Fin L)}
    {A : Op L} (hA : MFI.SupportedOn Y A) (hY : Y ⊆ HeavyTail.blockSites c b) (flips : FlipsIn F A)
    :
    ∃ B : Op (c.blocksFun b), WeakLink.blockOp c b B = A ∧ (A.IsHermitian → B.IsHermitian) ∧ ‖B‖ ≤ ‖A‖ ∧
      FlipsIn (Finset.univ.filter fun x => c.embedding b x ∈ F) B := by
  classical
  let W := HeavyTail.blockSites c b
  let emb (s : Config (c.blocksFun b)) := (WeakLink.blockEquiv c).symm
    (Function.update (fun i : Fin c.length => (0 : Config (c.blocksFun i))) b s)
  have res (s) (d : Fin c.length) : WeakLink.blockRes c d (emb s) =
      Function.update (fun i : Fin c.length => (0 : Config (c.blocksFun i))) b s d :=
    congrFun ((WeakLink.blockEquiv c).apply_symm_apply (Function.update (fun i : Fin c.length => (0 : Config (c.blocksFun i))) b s)) d
  have inside (s) (x) : emb s (c.embedding b x) = s x :=
    congrFun ((res s b).trans (Function.update_self ..)) x
  have outside (s) (j : Fin L) (hj : j ∉ W) : emb s j = 0 := by
    obtain ⟨d,x,rfl⟩ := WeakLink.exists_embedding_eq c j
    have hne : d ≠ b := by rintro rfl; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.index_embedding ..⟩)
    exact congrFun ((res s d).trans (Function.update_of_ne hne ..)) x
  let B := A.submatrix emb emb
  refine ⟨B,?_,fun hh => hh.submatrix emb,norm_submatrix_le A emb (fun _ _ e => funext fun x => by
    simpa only [inside] using congrFun e (c.embedding b x)),?_⟩
  · let X := WeakLink.blockOp c b B
    have hX : MFI.SupportedOn W X := fun j hj P =>
      (HeavyTail.blockOp_commute_siteOp c b B j P (fun he => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))).symm
    have fixX := WeakLink.localize_eq_of_commute X W fun j hj P => (hX j hj P).symm
    have fixA := WeakLink.localize_eq_of_commute A W fun j hj P => ((hA.mono hY) j hj P).symm
    have on (s : Config L) (j : Fin L) (hj : j ∈ W) : s j = emb (WeakLink.blockRes c b s) j := by
      obtain ⟨d,x,rfl⟩ := WeakLink.exists_embedding_eq c j
      have he := (Finset.mem_filter.mp hj).2
      rw [c.index_embedding] at he
      subst d
      exact (inside (WeakLink.blockRes c b s) x).symm
    have atEmb (s t : Config (c.blocksFun b)) : X (emb s) (emb t) = B s t := by
      change (∏ d, (Function.update (fun i : Fin c.length => (1 : Op (c.blocksFun i))) b B d)
        (WeakLink.blockRes c d (emb s)) (WeakLink.blockRes c d (emb t))) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
      simp only [res,Function.update_self]
      rw [Finset.prod_eq_one (fun d hd => by simp only [Function.update_of_ne (Finset.ne_of_mem_erase hd),Matrix.one_apply_eq]),mul_one]
    ext s t
    change X s t = A s t
    by_cases he : ∀ j, j ∉ W → s j = t j
    · have hout (j : Fin L) (hj : j ∉ W) : emb (WeakLink.blockRes c b s) j = emb (WeakLink.blockRes c b t) j := by
        rw [outside _ _ hj,outside _ _ hj]
      exact (fixed_apply_congr fixX (on s) (on t) he hout).trans
        ((atEmb ..).trans (fixed_apply_congr fixA (on s) (on t) he hout).symm)
    · push Not at he
      obtain ⟨j,hj,hst⟩ := he
      rw [fixed_apply_eq_zero fixX hj hst,fixed_apply_eq_zero fixA hj hst]
  · rintro s t ⟨x,hx,hst⟩
    exact flips _ _ ⟨c.embedding b x,by simpa using hx,by simpa only [inside] using hst⟩

theorem compress_operator_to_block (c : Composition L) (b : Fin c.length) {Y : Finset (Fin L)}
    {A : Op L} (hA : MFI.SupportedOn Y A) (hY : Y ⊆ HeavyTail.blockSites c b) :
    ∃ B : Op (c.blocksFun b), WeakLink.blockOp c b B = A ∧ (A.IsHermitian → B.IsHermitian) ∧ ‖B‖ ≤ ‖A‖ ∧
      FlipsIn (Finset.univ.filter fun x => c.embedding b x ∈ Y) B := by
  apply compress_operator_with_flips c b hA hY
  have fix := WeakLink.localize_eq_of_commute A Y fun j hj P => (hA j hj P).symm
  exact fun _ _ ⟨_,out,ne⟩ => fixed_apply_eq_zero fix out ne

/-- Hermitian interactions compress to Hermitian interactions on the box. -/
theorem compress_to_block (c : Composition L) (b : Fin c.length) {Y : Finset (Fin L)}
    {A : Op L} (hA : MFI.SupportedOn Y A) (hY : Y ⊆ HeavyTail.blockSites c b)
    (hh : A.IsHermitian) :
    ∃ B : Op (c.blocksFun b), WeakLink.blockOp c b B = A ∧ B.IsHermitian ∧ ‖B‖ ≤ ‖A‖ ∧
      FlipsIn (Finset.univ.filter fun x => c.embedding b x ∈ Y) B := by
  obtain ⟨B,he,hherm,hn,hf⟩ := compress_operator_to_block c b hA hY
  exact ⟨B,he,hherm hh,hn,hf⟩

def residualStart (j : Fin L) (r : ℕ) := j.val-(r+1)

def residualLength (j : Fin L) (r : ℕ) := min L (j.val+r+2)-residualStart j r

/-- A physical gap on a ball with one spectator on either side gives an
exact rotation of the supplied local error in the full diagonal background. -/
theorem BoxSep.rotate_supported {J Δ γ η v : ℝ} {ω : Disorder} {o r : ℕ} (j : Fin L)
    (hbox : BoxSep J Δ ω (o+residualStart j r) (residualLength j r) γ)
    (hγ : 0 < γ) (hhops : (residualLength j r-1 : ℕ)*(2*|J|) ≤ η) (hsmall : 4*η ≤ γ)
    {E : Op L} (hE : MFI.SupportedOn (ball j r) E) (hh : E.IsHermitian)
    (hv : ‖E‖ ≤ v) (hvγ : 8*v ≤ γ-2*η) :
    ∃ S : unitaryGroup (Config L) ℂ, MFI.SupportedOn (ball j (r+1)) (S : Op L) ∧
      (inEigenbasis S (boxHam 0 Δ ω o L + E)).IsDiag ∧
      ‖(S : Op L)-1‖ ≤ 4*2^(2*r+1)*v/(γ-2*η) := by
  have hj := j.isLt
  obtain ⟨c,b,ha,hm⟩ := exists_block (residualStart j r) (residualLength j r)
    (by unfold residualLength residualStart; omega) (by unfold residualLength residualStart; omega : _ ≤ L)
  have inner : ball j r ⊆ HeavyTail.blockSites c b := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(HeavyTail.index_eq_iff c b x).mpr ?_⟩
    simp [ball] at hx
    rw [ha,hm]; unfold residualLength residualStart; omega
  have outer : HeavyTail.blockSites c b ⊆ ball j (r+1) := by
    intro x hx
    have h := (HeavyTail.index_eq_iff c b x).mp (Finset.mem_filter.mp hx).2
    rw [ha,hm] at h
    dsimp [residualLength,residualStart] at h
    simp [ball]; omega
  let F := Finset.univ.filter fun x => c.embedding b x ∈ ball j r
  have shield : Shielded c b F := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Composition.coe_embedding] at h
    dsimp [residualLength,residualStart] at hm ha
    constructor <;> omega
  have hcard : F.card ≤ 2*r+1 := by
    refine (Finset.card_le_card_of_injOn (c.embedding b) (fun x hx => (Finset.mem_filter.mp hx).2)
      (c.embedding b).injective.injOn).trans (MFI.card_ball_le j r)
  obtain ⟨B,he,hB,hn,hf⟩ := compress_to_block c b hE inner hh
  obtain ⟨S,hs,hd,hnear⟩ := BoxSep.shielded_rotation c b (by simpa only [ha,hm] using hbox)
    shield B hB hf hγ (by simpa only [hm] using hhops) hsmall (hn.trans hv) hvγ
  refine ⟨S,hs.support.mono outer,he ▸ hd,hnear.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hv0 := (norm_nonneg E).trans hv
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard) (by norm_num)) hv0

end BoundedMBL
