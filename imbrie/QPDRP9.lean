import imbrie.QXFinal3
import imbrie.I1Reach

/-!
# QPDRP9: the `card` item of the late core row (`|S| ≤ C_Q m`)

`S` = the coordinates of the box `Q_B = boxS …` of a birth (guard `S_B`, clock `k + 1`, tag
`m = a_{k+1}`): the coordinates `(site, Fin 3)` of the sites `[lo − 1, hi]` of the box (the
radius reads `h_i, Γ_i` on `Q` and the bonds `J_{lo−1..hi}`).  The route is
`|coords| ≤ 3 (|Q_B| + 1)`, `|Q_B| ≤ |S_B| + 2 (K_cmp a + reach + C_inv a + 3)`,
(A5) `|S_B| ≤ G a_{k+1}` and `reach ≤ H a_{k+1}` (`I1Reach.reach_le`).  The constant needed is
`cQneed F = 3 (G + 2 (K_cmp + C_inv + H)) + 21`, `H = c q_- / (q_- − 1)`, `c = C_inv + K_cmp + 3`;
`q.CQ` is a free parameter of `QXFinal3.Par`, so the statement is under `cQneed ≤ CQ`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel

namespace QPDRP9

/-- The coordinates of the sites `[lo − 1, hi]` of a box (all three `Fin 3` slots). -/
def boxCoords (e : CD.Key) (Q : Birth.Geometry.Ival) : Finset (QPT1Price.coords e) :=
  Finset.univ.filter fun c => c.1.1 ∈ Finset.Icc (Q.lo - 1) Q.hi

theorem card_boxCoords_le (e : CD.Key) (Q : Birth.Geometry.Ival) :
    (boxCoords e Q).card ≤ 3 * (Q.len + 1) := by
  have h : (boxCoords e Q).card ≤
      ((Finset.Icc (Q.lo - 1) Q.hi) ×ˢ (Finset.univ : Finset (Fin 3))).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.1) ?_ ?_
    · intro c hc
      simp only [boxCoords, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Finset.mem_coe, Set.mem_univ,
        and_true]
      exact hc
    · intro a _ b _ hab
      exact Subtype.ext hab
  refine h.trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  simp only [Birth.Geometry.Ival.hi, Birth.Geometry.Ival.len]
  omega

theorem len_boxOf_le (o : ℤ) (L : ℕ) (S : PP.Iv) (r : ℕ) :
    (PX.RP.boxOf o L S r).len ≤ S.len + 2 * r := by
  simp only [PX.RP.boxOf, PX.RP.absIv, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds,
    Birth.Geometry.Ival.pad, Birth.Geometry.Ival.len, Birth.Geometry.Ival.hi, PP.Iv.len]
  have := S.le
  omega


/-- The reach `h_k` of the box parameters, as a real, is `≤ H a_{k+1}` along a geometric schedule. -/
theorem reach_le_real (bp : PX.RP.BoxPar) (P : PX.Params) (par : PP.RegParams)
    (hsch : ∀ j, P.a j = par.a j) (k : ℕ) {H : ℝ}
    (hH : ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) * par.qm / (par.qm - 1) ≤ H) :
    ((PX.RP.reach bp P (k + 1) : ℕ) : ℝ) ≤ H * par.a (k + 1) := by
  have hs : I1Reach.Sched (fun j => (par.a j : ℝ)) par.qm :=
    ⟨fun j => by exact_mod_cast par.a_pos j, par.qm_gt, fun j => par.lo_ratio j⟩
  have h := I1Reach.reach_le hs (Nat.cast_nonneg (bp.Cinv + bp.Kcmp + 3)) hH (k + 1)
  refine le_trans ?_ h
  unfold PX.RP.reach I1Reach.reach
  push_cast
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.Ico bp.k0 (k + 1), ((bp.Cinv : ℝ) + bp.Kcmp + 3) * (P.a i : ℝ)
      = ∑ i ∈ Finset.Ico bp.k0 (k + 1), ((bp.Cinv : ℝ) + bp.Kcmp + 3) * (par.a i : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [hsch i]
    _ ≤ ∑ i ∈ Finset.range (k + 1 + 1), ((bp.Cinv : ℝ) + bp.Kcmp + 3) * (par.a i : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
        intro i hi
        simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
        omega

/-- `H = c q_- / (q_- − 1)`, `c = C_inv + K_cmp + 3`: the reach constant. -/
def Hof (F : QPRun.RuleFam) : ℝ :=
  ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) * F.par.qm / (F.par.qm - 1)

/-- **The constant that `C_Q` must dominate.** -/
def cQneed (F : QPRun.RuleFam) : ℝ :=
  3 * (F.par.G + 2 * ((F.bp.Kcmp : ℝ) + F.bp.Cinv + Hof F)) + 21

/-- **`card`**: the coordinates of the box of a birth with guard `S` (clock `k + 1`, tag
`m = a_{k+1}`), given (A5) `|S| ≤ G a_{k+1}`, number at most `C_Q m` once `cQneed F ≤ C_Q`. -/
theorem card_boxS (F : QPRun.RuleFam) (γ : ℝ) (hs : ∀ j, (F.P γ).a j = F.par.a j) (e : CD.Key)
    (ω : Disorder) (L k : ℕ) (S : PP.Iv) (hS : (S.len : ℝ) ≤ F.par.G * F.par.a (k + 1))
    {CQ : ℝ} (hCQ : cQneed F ≤ CQ) :
    ((boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) S)).card : ℝ) ≤
      CQ * (F.par.a (k + 1) : ℕ) := by
  have ha1 : (1 : ℝ) ≤ F.par.a (k + 1) := by exact_mod_cast F.par.a_pos (k + 1)
  have hPa : (F.Pr γ ω).a (k + 1) = F.par.a (k + 1) := hs (k + 1)
  have hreach := reach_le_real F.bp (F.Pr γ ω) F.par (fun j => hs j) k (H := Hof F) le_rfl
  have hlen := len_boxOf_le 0 L S (F.bp.Kcmp * (F.Pr γ ω).a (k + 1) +
    (PX.RP.reach F.bp (F.Pr γ ω) (k + 1) + F.bp.Cinv * (F.Pr γ ω).a (k + 1) + 3))
  have hc := card_boxCoords_le e (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) S)
  unfold I1WRun.boxS at hc ⊢
  rw [hPa] at hlen
  have h1 : ((boxCoords e (PX.RP.boxOf 0 L S (F.bp.Kcmp * (F.Pr γ ω).a (k + 1) +
      (PX.RP.reach F.bp (F.Pr γ ω) (k + 1) + F.bp.Cinv * (F.Pr γ ω).a (k + 1) + 3)))).card : ℝ) ≤
      3 * ((S.len : ℝ) + 2 * ((F.bp.Kcmp : ℝ) * F.par.a (k + 1) +
        (((PX.RP.reach F.bp (F.Pr γ ω) (k + 1) : ℕ) : ℝ) + F.bp.Cinv * F.par.a (k + 1) + 3)) + 1) := by
    rw [hPa] at hc ⊢
    have := le_trans hc (Nat.mul_le_mul_left 3 (Nat.succ_le_succ hlen))
    have h2 : (((boxCoords e (PX.RP.boxOf 0 L S (F.bp.Kcmp * F.par.a (k + 1) +
      (PX.RP.reach F.bp (F.Pr γ ω) (k + 1) + F.bp.Cinv * F.par.a (k + 1) + 3)))).card : ℕ) : ℝ) ≤
      ((3 * (S.len + 2 * (F.bp.Kcmp * F.par.a (k + 1) +
      (PX.RP.reach F.bp (F.Pr γ ω) (k + 1) + F.bp.Cinv * F.par.a (k + 1) + 3)) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hc.trans (by omega)
    push_cast at h2
    exact h2
  have h3 : (CQ - cQneed F) * (F.par.a (k + 1) : ℝ) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  unfold cQneed at h3
  rw [hPa] at h1 ⊢
  linarith [h1, hreach, hS, ha1, h3]

open QXFinal3 in
/-- **`card` at `F3`**: `|S| ≤ q.CQ · m` for the coordinates of the box of a birth of tag
`m = a_{k+1}`, whenever the parameter `q.CQ` dominates `cQneed (F3 P q)` (and (A5) holds). -/
theorem card_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) (e : CD.Key) (ω : Disorder) (L k : ℕ)
    (S : PP.Iv) (hS : (S.len : ℝ) ≤ (F3 P q).par.G * (F3 P q).par.a (k + 1))
    (hCQ : cQneed (F3 P q) ≤ (q.CQ : ℝ)) :
    ((boxCoords e (I1WRun.boxS (F3 P q).bp ((F3 P q).Pr γ ω) 0 L (k + 1) S)).card : ℝ) ≤
      (q.CQ : ℝ) * ((F3 P q).par.a (k + 1) : ℕ) :=
  card_boxS (F3 P q) γ (fun _ => rfl) e ω L k S hS hCQ

end QPDRP9

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPDRP9
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QXFinal3 in

theorem card_F3g (P : DisorderLaw) (q : Par) (γ : ℝ) (e : CD.Key) (ω : Disorder) (L k : ℕ)
    (S : PP.Iv) (hS : (S.len : ℝ) ≤ (F3g Crec P q).par.G * (F3g Crec P q).par.a (k + 1))
    (hCQ : cQneed (F3g Crec P q) ≤ (q.CQ : ℝ)) :
    ((boxCoords e (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) 0 L (k + 1) S)).card : ℝ) ≤
      (q.CQ : ℝ) * ((F3g Crec P q).par.a (k + 1) : ℕ) :=
  card_boxS (F3g Crec P q) γ (fun _ => rfl) e ω L k S hS hCQ

end QPDRP9
