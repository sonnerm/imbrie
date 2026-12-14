import imbrie.ext.bounded_mbl.OrbitalDiagonal
import imbrie.ext.bounded_mbl.OrbitalMatchingLaw

/-! # Local variation of the orbital Ising couplings from the bare bonds -/

open Matrix Anderson MBL MeasureTheory
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}

/-- Adjacency matrix of one undirected bond. -/
def barePair (i j x y : Fin L) : ℝ :=
  (if x=i ∧ y=j then 1 else 0) + (if x=j ∧ y=i then 1 else 0)

theorem barePair_symm (i j x y : Fin L) : barePair i j x y=barePair i j y x := by
  simp only [barePair,and_comm (a := y=i),and_comm (a := y=j),add_comm]

theorem bondWeight_symm (f g : Fin L → ℝ) (x y : Fin L) :
    bondWeight f g x y=bondWeight f g y x := by unfold bondWeight; ring

private theorem off_sq {a : Fin L → ℝ} (unit : ∑ k,(a k)^2=1) {i j : Fin L} (ne : i≠j) :
    (a j)^2 ≤ 1-(a i)^2 := by
  have e := Finset.sum_erase_add (s := Finset.univ) (fun k => (a k)^2) (Finset.mem_univ i)
  rw [unit] at e
  have b := Finset.single_le_sum (f := fun k => (a k)^2) (fun k _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ j⟩)
  linarith

private theorem main_minor (f g : Fin L → ℝ) (hf : ∑ k,(f k)^2=1) (hg : ∑ k,(g k)^2=1)
    (i j : Fin L) (ne : i≠j) :
    1-bondWeight f g i j ≤ 2*((1-(f i)^2)+(1-(g j)^2)) := by
  have ub (u : Fin L → ℝ) (hu : ∑ k,(u k)^2=1) (k : Fin L) : |u k| ≤ 1 := by
    have b := Finset.single_le_sum (s := Finset.univ) (f := fun k => (u k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k)
    rw [hu] at b
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using b)
  have cross : f i*g j*(f j*g i) ≤ |f j*g i| := by
    exact (le_abs_self _).trans (by
      rw [abs_mul,abs_mul (f i)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul (ub f hf i) (ub g hg j)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have prod := mul_nonneg (sub_nonneg.mpr (show (f i)^2≤1 by nlinarith only [ub f hf i,sq_abs (f i),abs_nonneg (f i)]))
    (sub_nonneg.mpr (show (g j)^2≤1 by nlinarith only [ub g hg j,sq_abs (g j),abs_nonneg (g j)]))
  rw [abs_mul] at cross
  unfold bondWeight
  nlinarith only [cross,sq_nonneg (|f j|-|g i|),sq_abs (f j),sq_abs (g i),
    off_sq hf ne,off_sq hg ne.symm,prod,sq_nonneg (f j*g i)]

/-- Absolute discrepancy of one oriented row of the physical bond. The
far contribution is the probability mass at the two physical endpoints. -/
private theorem bond_row_drift (V : Matrix (Fin L) (Fin L) ℝ)
    (row : ∀ x, ∑ k,(V x k)^2=1) (col : ∀ k, ∑ x,(V x k)^2=1)
    (i j : Fin L) (ne : i≠j) (orth : ∑ k,V k i*V k j=0) (x : Fin L) :
    ∑ y, |bondWeight (V.col i) (V.col j) x y-barePair i j x y| ≤
      (if i=x then 0 else (V x i)^2)+(if j=x then 0 else (V x j)^2)+
      (if x=i ∨ x=j then 4*((1-(V i i)^2)+(1-(V j j)^2)) else 0) := by
  let w := bondWeight (V.col i) (V.col j)
  have wn (x y) : 0≤w x y := sq_nonneg _
  have total (x) : ∑ y,w x y=(V x i)^2+(V x j)^2 := bondWeight_row _ _ (col i) (col j) orth x
  have close := main_minor (V.col i) (V.col j) (col i) (col j) i j ne
  change 1-w i j ≤ 2*((1-(V i i)^2)+(1-(V j j)^2)) at close
  have near (x k : Fin L) :
      ∑ y, |w x y-(if y=k then 1 else 0)| ≤ 2*(1-w x k) := by
    have rowBound : ∑ y,w x y ≤ 1 := by rw [total]; linarith only [off_sq (row x) ne]
    have wk := (Finset.single_le_sum (s := Finset.univ) (f := w x) (fun y _ => wn x y) (Finset.mem_univ k)).trans rowBound
    have term y : |w x y-(if y=k then 1 else 0)|=w x y+(if y=k then 1-2*w x k else 0) := by
      by_cases eq : y=k
      · subst y; rw [ite_eq_left rfl,ite_eq_left rfl,abs_of_nonpos (sub_nonpos.mpr wk)]; ring
      · simp [eq,abs_of_nonneg (wn x y)]
    simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    linarith
  change ∑ y, |w x y-barePair i j x y| ≤ _
  by_cases xi : x=i
  · subst x
    simp [barePair,ne,ne.symm]
    linarith only [near i j,close,sq_nonneg (V i j)]
  by_cases xj : x=j
  · subst x
    simp [barePair,ne,ne.symm]
    have rel : w j i=w i j := bondWeight_symm ..
    linarith only [near j i,rel,close,sq_nonneg (V j i)]
  simp [barePair,xi,xj,Ne.symm xi,Ne.symm xj,abs_of_nonneg (wn _ _),total]

/-- Samplewise bound for the incident Ising error. Only the loss at x and
the endpoints of physical bonds touching x enter. -/
def hartreeGuard {n : ℕ} (J : ℝ) (ω : Disorder) (x : Fin (n+1)) :=
  2*siteLeak J ω x + 4*∑ e : Fin n, if x=e.castSucc ∨ x=e.succ then
    siteLeak J ω e.castSucc + siteLeak J ω e.succ else 0

theorem physical_hartree_guard {n : ℕ} (J : ℝ) (ω : Disorder) (x : Fin (n+1)) :
    let V := freeRows J ω (n+1)
    ∑ e : Fin n, ∑ y, |bondWeight (V.col e.castSucc) (V.col e.succ) x y-barePair e.castSucc e.succ x y| ≤
      hartreeGuard J ω x := by
  intro V
  let off (k : Fin (n+1)) := if k=x then 0 else (V x k)^2
  have sumOff : ∑ k,off k=siteLeak J ω x := by
    have h := Finset.sum_erase_add (s := Finset.univ) (fun k => (V x k)^2) (Finset.mem_univ x)
    rw [show ∑ k,(V x k)^2=1 from freeRows_norm ..] at h
    rw [← Finset.sum_erase_add (s := Finset.univ) off (Finset.mem_univ x)]
    simp only [off,ite_true,add_zero]
    rw [Finset.sum_congr rfl (fun k hk => ite_eq_right (Finset.mem_erase.mp hk).1)]
    dsimp only [siteLeak,V] at *; linarith
  have side (p : Fin n ↪ Fin (n+1)) : ∑ e, off (p e) ≤ siteLeak J ω x := by
    rw [← sumOff,← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by dsimp [off]; split <;> positivity)
  let S (e : Fin n) := if x=e.castSucc ∨ x=e.succ then siteLeak J ω e.castSucc+siteLeak J ω e.succ else 0
  have each (e : Fin n) : (∑ y, |bondWeight (V.col e.castSucc) (V.col e.succ) x y-barePair e.castSucc e.succ x y|) ≤
      off e.castSucc+off e.succ+4*S e := by
    have ne : e.castSucc≠e.succ := by intro eq; have := congrArg Fin.val eq; simp at this
    have b := bond_row_drift V (freeRows_norm J ω) (fun k => by simpa only [← sq,ite_true] using freeRows_columns J ω k k)
      e.castSucc e.succ ne (by simpa only [ite_eq_right ne] using freeRows_columns J ω e.castSucc e.succ) x
    simpa only [off,S,siteLeak,V,mul_ite,mul_zero] using b
  refine (Finset.sum_le_sum fun e _ => each e).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  change _ ≤ 2*siteLeak J ω x+4*∑ e,S e
  have l : ∑ e : Fin n, off e.castSucc ≤ siteLeak J ω x := side Fin.castSuccEmb
  have r : ∑ e : Fin n, off e.succ ≤ siteLeak J ω x := side (Fin.succEmb n)
  linarith only [l,r]

theorem hartreeGuard_nonneg {n : ℕ} (J : ℝ) (ω : Disorder) (x : Fin (n+1)) : 0 ≤ hartreeGuard J ω x := by
  unfold hartreeGuard
  have nn e : 0 ≤ (if x=Fin.castSucc e ∨ x=e.succ then siteLeak J ω e.castSucc + siteLeak J ω e.succ else 0) := by
    split <;> simp [add_nonneg,siteLeak_nonneg]
  linarith only [siteLeak_nonneg J ω x,Finset.sum_nonneg (s := Finset.univ) (fun e _ => nn e)]

theorem hartreeGuard_integrable {n : ℕ} (J : ℝ) (x : Fin (n+1)) : Integrable (fun ω => hartreeGuard J ω x) law := by
  apply ((siteLeak_integrable J x).const_mul 2).add
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro e _
  split
  · exact (siteLeak_integrable J _).add (siteLeak_integrable J _)
  · exact integrable_zero _ _ _

theorem mean_hartreeGuard {n : ℕ} (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (x : Fin (n+1)) :
    (∫ ω, hartreeGuard J ω x ∂law) ≤ 18*(32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J) := by
  let b := 32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J
  have bn : 0≤b := by dsimp [b,spinPrefactor,spinRate]; positivity
  let hit (e : Fin n) := x=e.castSucc ∨ x=e.succ
  let term (e : Fin n) (ω : Disorder) := if hit e then siteLeak J ω e.castSucc+siteLeak J ω e.succ else 0
  have ti (e : Fin n) : Integrable (term e) law := by
    dsimp only [term]; split
    · exact (siteLeak_integrable J _).add (siteLeak_integrable J _)
    · exact integrable_zero _ _ _
  have bound e : (∫ ω,term e ω ∂law) ≤ (if x=e.castSucc then 2*b else 0)+(if x=e.succ then 2*b else 0) := by
    have l : (∫ ω,siteLeak J ω e.castSucc ∂law) ≤ b := mean_siteLeak J hJ small _
    have r : (∫ ω,siteLeak J ω e.succ ∂law) ≤ b := mean_siteLeak J hJ small _
    unfold term hit
    split_ifs <;> simp_all [integral_add (siteLeak_integrable ..) (siteLeak_integrable ..)] <;> linarith
  have side (p : Fin n ↪ Fin (n+1)) : (∑ e,if x=p e then 2*b else 0) ≤ 2*b := by
    let f (k : Fin (n+1)) := if x=k then 2*b else 0
    change ∑ e, f (p e) ≤ _
    rw [← Finset.sum_map]
    calc
      _ ≤ ∑ k,f k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by dsimp [f]; split <;> positivity)
      _ = _ := by simp [f]
  change (∫ ω,2*siteLeak J ω x+4*(∑ e,term e ω) ∂law) ≤ 18*b
  rw [integral_add ((siteLeak_integrable J x).const_mul _) ((integrable_finsetSum _ (fun e _ => ti e)).const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun e _ => ti e)]
  have total := Finset.sum_le_sum (s := Finset.univ) fun e _ => bound e
  rw [Finset.sum_add_distrib] at total
  have l : (∑ e : Fin n, if x=e.castSucc then 2*b else 0) ≤ 2*b := side Fin.castSuccEmb
  have r : (∑ e : Fin n, if x=e.succ then 2*b else 0) ≤ 2*b := side (Fin.succEmb n)
  have base : (∫ ω,siteLeak J ω x ∂law) ≤ b := mean_siteLeak J hJ small x
  linarith only [l,r,base,total]

end BoundedMBL.FreeRotation
