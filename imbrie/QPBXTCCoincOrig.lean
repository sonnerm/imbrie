import imbrie.QPBXTCCoincNum

/-! # QPBXTCCoincOrig · the residual `QOrig`, reduced to a constant inequality and a pending floor

Round QA (2026-12-08), log `QP_TCCOINC_log.md`.

`QOrig` (`QPBXTCCoincNum`) is the only open case of `PassNC`: a `q`-word whose seed `q` is an
**origin record** (`n_q = n_o`), with a crowded colleague `g` of the same grade. Its seed weight is
bounded only by the residual register: `α_q ≤ C_res (1+n_q)^5 D^{n_q}` (`pend_weight_le`, as in
`PWLoad.pendInv`). The comparison then needs `2 C_res (1+n_q)^5 x^{n_q} < 1`, `x = K_sh D δ_aux`,
which holds for `n_q ≥ 2` once `C_res` and `K_sh` are bounded (`pow_poly_le`), but not for `n_q = 1`
(`64 C_res K_sh D δ_aux` need not be `< 1`). Hence:

* `qOrig_of`: `QOrig P Y` from **`PendFloor P Y`** (every pending origin record has grade `≥ 2` or
  weight `≤ D^{grade}`) and **`CresNum P k`** (`2 C_res (1+n)^5 x^n < 1` for `n ≥ 2`).
* At `F3`, `CresNum` follows from the **constant inequality** `CresConst`:
  `486 · C_res · (K_sh θ)² < 1` (`cresNum_F3`; `x ≤ K_sh θ ≤ 1/(1024·27·183³)`). `C_res = max(CresOf, C_lo/16)`
  has no upper bound in the repository (`C_lo` = Schur cost of the residual bump), so this stays a
  hypothesis (numerically: `C_res θ ≈ 0.02` for the `CresOf` branch, so it holds unless `C_lo` is
  astronomically large; not checked).
* Headline: `treeLink_F3O_floor : CresConst → (PendFloor on the run) → TreeLinkStmtCO (F3 P q) γ (2/3)`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset
open ImbrieModel PX PX.PW

namespace QPBXTCCoinc

variable {L : ℕ}

/-! ## 1. Real inequalities -/

/-- **The weight comparison with a seed constant `A0`.** -/
theorem weight_core_gen {c αs αg K D δ A B A0 : ℝ} {ns sp S E : ℕ}
    (hc : c ≤ 2) (hαs0 : 0 ≤ αs) (hαs : αs ≤ A0 * D ^ ns) (hns : 1 ≤ ns)
    (hαg : 0 < αg) (hK : 1 ≤ K) (hD : 1 ≤ D) (hδ : 0 ≤ δ) (hA00 : 0 ≤ A0)
    (hx1 : K * D * δ ≤ 1) (hx : 2 * A0 * (K * D * δ) ^ ns < 1)
    (hA0 : 0 ≤ A) (hA : A ≤ K * δ ^ E * αg * D ^ sp) (hB0 : 0 ≤ B) (hB : B ≤ (K * D) ^ S)
    (hE : E = ns + sp + S) : c * αs * (A * B) < αg := by
  have hD0 : 0 ≤ D := by linarith
  have hKD : D ≤ K * D := le_mul_of_one_le_left hD0 hK
  have hx0 : 0 ≤ K * D * δ := by positivity
  have h1 : K * D ^ ns ≤ (K * D) ^ ns := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by omega)) (by positivity)
  have h2 : D ^ sp ≤ (K * D) ^ sp := pow_le_pow_left₀ hD0 hKD sp
  have h3 : (K * D * δ) ^ E ≤ (K * D * δ) ^ ns := pow_le_pow_of_le_one hx0 hx1 (by omega)
  calc c * αs * (A * B) ≤ 2 * (A0 * D ^ ns) * ((K * δ ^ E * αg * D ^ sp) * (K * D) ^ S) := by
        gcongr
    _ = 2 * A0 * αg * δ ^ E * ((K * D ^ ns) * D ^ sp * (K * D) ^ S) := by ring
    _ ≤ 2 * A0 * αg * δ ^ E * ((K * D) ^ ns * (K * D) ^ sp * (K * D) ^ S) := by gcongr
    _ = 2 * A0 * αg * (K * D * δ) ^ E := by
        rw [hE, ← pow_add, ← pow_add, mul_pow (K * D) δ]; ring
    _ ≤ 2 * A0 * αg * (K * D * δ) ^ ns := by gcongr
    _ = αg * (2 * A0 * (K * D * δ) ^ ns) := by ring
    _ < αg * 1 := by gcongr
    _ = αg := mul_one _

/-- `(1+n)^5 x^n ≤ 243 x²` for `n ≥ 2`, `0 ≤ x ≤ 1/8`. -/
theorem pow_poly_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8) :
    ∀ n : ℕ, 2 ≤ n → (1 + (n : ℝ)) ^ 5 * x ^ n ≤ 243 * x ^ 2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 + ((n + 1 : ℕ) : ℝ)) ≤ 4 / 3 * (1 + (n : ℝ)) := by push_cast; linarith
    have h2 : (1 + ((n + 1 : ℕ) : ℝ)) ^ 5 ≤ (4 / 3 * (1 + (n : ℝ))) ^ 5 :=
      pow_le_pow_left₀ (by positivity) h1 5
    have h3 : (4 / 3 * (1 + (n : ℝ))) ^ 5 * x = (1 + (n : ℝ)) ^ 5 * ((1024 / 243) * x) := by ring
    have h4 : (1024 / 243 : ℝ) * x ≤ 1 := by linarith
    have hp : 0 ≤ (1 + (n : ℝ)) ^ 5 := by positivity
    have hxn : 0 ≤ x ^ n := pow_nonneg hx0 n
    calc (1 + ((n + 1 : ℕ) : ℝ)) ^ 5 * x ^ (n + 1)
        = (1 + ((n + 1 : ℕ) : ℝ)) ^ 5 * x * x ^ n := by ring
      _ ≤ (4 / 3 * (1 + (n : ℝ))) ^ 5 * x * x ^ n := by gcongr
      _ = (1 + (n : ℝ)) ^ 5 * ((1024 / 243) * x) * x ^ n := by rw [h3]
      _ ≤ (1 + (n : ℝ)) ^ 5 * 1 * x ^ n := by gcongr
      _ = (1 + (n : ℝ)) ^ 5 * x ^ n := by ring
      _ ≤ 243 * x ^ 2 := ih

/-! ## 2. The pending weight bound and the comparison -/

section State
variable (P : Params) {ω : Disorder} {o : ℤ} {X : State L}

/-- **A pending record weighs at most `C_res (1+p)^5 D^p`** (`(J10′) resReg` and J10; the
argument of `PWLoad.pendInv`). -/
theorem pend_weight_le (hX : WellFormed P ω o X) (hH : GHist P ω o X) (q : X.pend.idx) :
    (X.pend.entry q).weight ≤
      P.Cres * (1 + ((X.pend.entry q).grade : ℝ)) ^ 5 * P.Dprev X.k ^ (X.pend.entry q).grade := by
  set y := (X.pend.entry q).anchor
  set p := (X.pend.entry q).grade
  obtain ⟨hq, -, R, hR⟩ := hH
  have hw : ∀ q', 0 ≤ (X.pend.entry q').resW y p := fun q' =>
    resW_nonneg _ (hX.j0.pend q').2.2.1.le y p
  have hsum : Summable fun q' => (X.pend.entry q').resW y p := resW_summable_of_pendGF hq y p
  have hraw : 0 ≤ ∑ r, (R.kind r).resW y p := by
    refine sum_nonneg fun r _ => ?_
    cases h : R.kind r with
    | res p' x α =>
      have := (hR.resData r p' x α h).2.1
      simp only [RawKind.resW]; split_ifs <;> linarith
    | _ => simp [RawKind.resW]
  have he : (X.pend.entry q).weight = (X.pend.entry q).resW y p := by
    unfold PRecord.resW; simp [y, p]
  calc (X.pend.entry q).weight = (X.pend.entry q).resW y p := he
    _ ≤ ∑' q', (X.pend.entry q').resW y p := hsum.le_tsum q fun q' _ => hw q'
    _ ≤ X.Nres y p := by have := hR.resReg y p; linarith
    _ ≤ _ := hX.j10.Nres y p

/-- **Weight, with a seed constant**: as `weight_lt`, for a seed weighing `≤ A0 D^{n_s}`. -/
theorem weight_lt_gen (hP : P.Valid) (hX : WellFormed P ω o X) (hH : GHist P ω o X)
    (hC : 0 ≤ P.Cinvt) (hx1 : P.Ksh * P.Dprev X.k * P.δaux ≤ 1)
    {m : ℕ} (ws : Fin m → Weak.AccIx P X) (k : Fin m) {c αs A0 : ℝ} {ns : ℕ}
    (hc : c ≤ 2) (hαs0 : 0 ≤ αs) (hA00 : 0 ≤ A0) (hαs : αs ≤ A0 * P.Dprev X.k ^ ns)
    (hns : 1 ≤ ns) (hx : 2 * A0 * (P.Ksh * P.Dprev X.k * P.δaux) ^ ns < 1)
    (hG : ns + ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2 = (X.ord.entry (ws k).1.1).grade) :
    c * αs * ∏ i, Weak.tWeight P X (ws i).1.1 (ws i).1.2 < (X.ord.entry (ws k).1.1).weight := by
  set D := P.Dprev X.k
  have hD : 1 ≤ D := J10Pass.one_le_Dprev P hP hC X.k
  have hK := hP.Ksh
  have hδ := hP.δaux_pos
  have hDδ : D * P.δaux ≤ 1 := by
    rw [mul_assoc] at hx1
    exact (le_mul_of_one_le_left (mul_nonneg (by linarith) hδ.le) hK).trans hx1
  set g := (ws k).1.1
  set R := Weak.reset P X g
  set sp := ((ws k).1.2.conns.map fun j => (X.atom j).grade).sum
  set S := ∑ i ∈ univ.erase k, Weak.tGrade P X (ws i).1.1 (ws i).1.2
  have hsum : ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2 = (R + sp) + S :=
    (Finset.add_sum_erase _ (fun i => Weak.tGrade P X (ws i).1.1 (ws i).1.2)
      (Finset.mem_univ k)).symm
  rw [← Finset.mul_prod_erase _ (fun i => Weak.tWeight P X (ws i).1.1 (ws i).1.2)
    (Finset.mem_univ k)]
  refine weight_core_gen (E := (X.ord.entry g).grade - R) (sp := sp) (S := S) hc hαs0 hαs hns
    (ord_weight_le P hX g).1 hK hD hδ.le hA00 hx1 hx (tWeight_nonneg P hP hX hH _ _)
    (tWeight_le_own P hP hX hH _ _)
    (Finset.prod_nonneg fun i _ => tWeight_nonneg P hP hX hH _ _) ?_ (by omega)
  calc ∏ i ∈ univ.erase k, Weak.tWeight P X (ws i).1.1 (ws i).1.2
      ≤ ∏ i ∈ univ.erase k, (P.Ksh * D) ^ Weak.tGrade P X (ws i).1.1 (ws i).1.2 :=
        Finset.prod_le_prod₀ (fun i _ => tWeight_nonneg P hP hX hH _ _)
          (fun i _ => tWeight_le P hP hX hH hD hDδ (ws i))
    _ = (P.Ksh * D) ^ S := Finset.prod_pow_eq_pow_sum _ _ _

end State

/-! ## 3. `QOrig` from a floor and a constant inequality -/

section Pass
variable (P : Params) (Y : GState L)

/-- **The pending floor**: every pending origin record (grade `= n_o`) has grade `≥ 2` or weight
`≤ D^{grade}`. (Origin records made by the run are `R_g` of selected `g`: grade `≥ a_k ≥ a_0`.) -/
def PendFloor : Prop :=
  ∀ q : Y.st.pend.idx, ¬ (Y.ori q).n < (Y.st.pend.entry q).grade →
    2 ≤ (Y.st.pend.entry q).grade ∨
      (Y.st.pend.entry q).weight ≤ P.Dprev Y.st.k ^ (Y.st.pend.entry q).grade

/-- **The residual comparison at clock `k`**: `2 C_res (1+n)^5 (K_sh D_{k−1} δ_aux)^n < 1` for `n ≥ 2`. -/
def CresNum (k : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → 2 * (P.Cres * (1 + (n : ℝ)) ^ 5) * (P.Ksh * P.Dprev k * P.δaux) ^ n < 1

variable {P Y}

/-- **`QOrig` from the pending floor and the residual comparison.** -/
theorem qOrig_of {ω : Disorder} {o : ℤ} (hP : P.Valid) (hX : WellFormed P ω o Y.st)
    (hH : GHist P ω o Y.st) (hC : 0 ≤ P.Cinvt) (hx : 2 * (P.Ksh * P.Dprev Y.st.k * P.δaux) < 1)
    (hF : PendFloor P Y) (hN : CresNum P Y.st.k) : QOrig P Y := by
  intro w k ho _ hg _ hw
  have hq := hX.j0.pend w.seed
  have hCres : 0 ≤ P.Cres := by linarith [hP.Cres]
  have hx1 : P.Ksh * P.Dprev Y.st.k * P.δaux ≤ 1 := by linarith
  refine absurd hw (ne_of_lt ?_)
  rcases hF w.seed ho with h2 | hα
  · exact weight_lt_gen P hP hX hH hC hx1 w.shells k (two_pow_div_fact_le _) hq.2.2.1.le
      (by positivity) (pend_weight_le P hX hH w.seed) hq.2.1 (hN _ h2) hg
  · exact weight_lt P hP hX hH hC hx w.shells k (two_pow_div_fact_le _) hq.2.2.1.le hα hq.2.1 hg

end Pass

/-! ## 4. At `F3` -/

section F3
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

/-- **The constant inequality** at T\*: `486 · C_res · (K_sh θ)² < 1`. -/
def CresConst : Prop :=
  486 * QPConstEx.CresT * (PX.SL.KshS * QPConstEx.θT) ^ 2 < 1

/-- **`CresNum` at `F3`, every clock**, from the constant inequality. -/
theorem cresNum_F3 (hc : CresConst) {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) (ω : Disorder)
    (k : ℕ) : CresNum ((QXFinal3.F3 Pd q).Pr γ ω) k := by
  intro n hn
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hC : 0 ≤ ((QXFinal3.F3 Pd q).P γ).Cinvt := h.compat.cinvt_nonneg
  have hkc : ((QXFinal3.F3 Pd q).P γ).kc ≠ ⊤ := QPConstEx.PT_kc_ne_top _
  have hD := Params.Dprev_mul_δaux_le h.valid h.small_θ hC hkc k
  have hDp : ∀ k', ((QXFinal3.F3 Pd q).Pr γ ω).Dprev k' = ((QXFinal3.F3 Pd q).P γ).Dprev k' := by
    intro k'
    induction k' with
    | zero => rfl
    | succ k' ih => rw [Params.Dprev, Params.Dprev, ih]; rfl
  have hKp : ((QXFinal3.F3 Pd q).Pr γ ω).Ksh = ((QXFinal3.F3 Pd q).P γ).Ksh := rfl
  have hδp : ((QXFinal3.F3 Pd q).Pr γ ω).δaux = ((QXFinal3.F3 Pd q).P γ).δaux := rfl
  have hRp : ((QXFinal3.F3 Pd q).Pr γ ω).Cres = ((QXFinal3.F3 Pd q).P γ).Cres := rfl
  have hK : ((QXFinal3.F3 Pd q).P γ).Ksh = PX.SL.KshS := h.compat.2.2.1.symm
  have hR : ((QXFinal3.F3 Pd q).P γ).Cres = QPConstEx.CresT := h.compat.2.2.2.1.symm
  rw [hDp k, hKp, hδp, hRp, hK, hR]
  have hKs := PX.SL.KshS_pos
  have hθ : QPConstEx.θT ≤ Count.theta0 QPConstEx.KbT := min_le_right _ _
  have hθ0 : Count.theta0 QPConstEx.KbT = 1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3) := by
    simp [Count.theta0, QPConstEx.KbT]
  have hθpos := QPConstEx.θT_pos
  set Dd := ((QXFinal3.F3 Pd q).P γ).Dprev k * ((QXFinal3.F3 Pd q).P γ).δaux
  have hP := h.valid
  have hDd0 : 0 ≤ Dd := mul_nonneg (le_trans zero_le_one (J10Pass.one_le_Dprev _ hP hC k))
    hP.δaux_pos.le
  have hy : PX.SL.KshS * QPConstEx.θT ≤ 1 / (1024 * 27 * 183 ^ 3) := by
    have := mul_le_mul_of_nonneg_left (hθ.trans hθ0.le) hKs.le
    have e : PX.SL.KshS * (1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3)) = 1 / (1024 * 27 * 183 ^ 3) := by
      field_simp
    linarith
  have hx0 : 0 ≤ PX.SL.KshS * Dd := mul_nonneg hKs.le hDd0
  have hxy : PX.SL.KshS * Dd ≤ PX.SL.KshS * QPConstEx.θT :=
    mul_le_mul_of_nonneg_left hD hKs.le
  have hy8 : PX.SL.KshS * QPConstEx.θT ≤ 1 / 8 := hy.trans (by norm_num)
  have hpoly := pow_poly_le (mul_nonneg hKs.le hθpos.le) hy8 n hn
  have hCres : 0 ≤ QPConstEx.CresT := le_trans (by norm_num) QPConstEx.CresT_ge_two
  have hmono : (PX.SL.KshS * Dd) ^ n ≤ (PX.SL.KshS * QPConstEx.θT) ^ n := pow_le_pow_left₀ hx0 hxy n
  have hp5 : 0 ≤ (1 + (n : ℝ)) ^ 5 := by positivity
  have e2 : PX.SL.KshS * ((QXFinal3.F3 Pd q).P γ).Dprev k * ((QXFinal3.F3 Pd q).P γ).δaux =
      PX.SL.KshS * Dd := by rw [mul_assoc]
  rw [e2]
  calc 2 * (QPConstEx.CresT * (1 + (n : ℝ)) ^ 5) * (PX.SL.KshS * Dd) ^ n
      ≤ 2 * QPConstEx.CresT * ((1 + (n : ℝ)) ^ 5 * (PX.SL.KshS * QPConstEx.θT) ^ n) := by
        rw [show 2 * (QPConstEx.CresT * (1 + (n : ℝ)) ^ 5) * (PX.SL.KshS * Dd) ^ n =
          2 * QPConstEx.CresT * ((1 + (n : ℝ)) ^ 5 * (PX.SL.KshS * Dd) ^ n) by ring]
        gcongr
    _ ≤ 2 * QPConstEx.CresT * (243 * (PX.SL.KshS * QPConstEx.θT) ^ 2) := by gcongr
    _ = 486 * QPConstEx.CresT * (PX.SL.KshS * QPConstEx.θT) ^ 2 := by ring
    _ < 1 := hc

/-- **The pending floor along the canonical run at `F3`.** -/
def PendFloorStmt (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → ∀ j,
    PendFloor ((QXFinal3.F3 Pd q).Pr γ ω) ((QXFinal3.F3 Pd q).runAt γ ω L j).1

/-- **`QOrigStmt` at `F3`** from the constant inequality and the pending floor. -/
theorem qOrigStmt_F3 (hc : CresConst) {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ)
    (hF : PendFloorStmt (Pd := Pd) (q := q) γ) : QOrigStmt (Pd := Pd) (q := q) γ := by
  intro L ω hω j
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hI := QPFacts.run_inv h hω L j
  have hP : ((QXFinal3.F3 Pd q).Pr γ ω).Valid := SH.withRq_valid _ h.valid
  have hC : 0 ≤ ((QXFinal3.F3 Pd q).Pr γ ω).Cinvt := h.compat.cinvt_nonneg
  exact qOrig_of hP hI.1.wf hI.1.hist hC (twoKDδ_F3 hγ ω _) (hF L ω hω j)
    (cresNum_F3 hc hγ ω _)

/-- **TREE-LINK at `F3`, `cutYO`, `θ = 2/3`**, from the constant inequality and the pending floor. -/
theorem treeLink_F3O_floor (hc : CresConst) {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ)
    (hF : PendFloorStmt (Pd := Pd) (q := q) γ) : QPBXTCLink.TreeLinkStmtCO (QXFinal3.F3 Pd q) γ (2 / 3) :=
  treeLink_F3O hγ (qOrigStmt_F3 hc hγ hF)

end F3

end QPBXTCCoinc

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCCoinc
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

set_option linter.unusedSectionVars false in
theorem cresNum_F3g (hc : CresConst) {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) (ω : Disorder)
    (k : ℕ) : CresNum ((QXFinal3.F3g Crec Pd q).Pr γ ω) k := by
  intro n hn
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hC : 0 ≤ ((QXFinal3.F3g Crec Pd q).P γ).Cinvt := h.compat.cinvt_nonneg
  have hkc : ((QXFinal3.F3g Crec Pd q).P γ).kc ≠ ⊤ := QPConstEx.PT_kc_ne_top _
  have hD := Params.Dprev_mul_δaux_le h.valid h.small_θ hC hkc k
  have hDp : ∀ k', ((QXFinal3.F3g Crec Pd q).Pr γ ω).Dprev k' = ((QXFinal3.F3g Crec Pd q).P γ).Dprev k' := by
    intro k'
    induction k' with
    | zero => rfl
    | succ k' ih => rw [Params.Dprev, Params.Dprev, ih]; rfl
  have hKp : ((QXFinal3.F3g Crec Pd q).Pr γ ω).Ksh = ((QXFinal3.F3g Crec Pd q).P γ).Ksh := rfl
  have hδp : ((QXFinal3.F3g Crec Pd q).Pr γ ω).δaux = ((QXFinal3.F3g Crec Pd q).P γ).δaux := rfl
  have hRp : ((QXFinal3.F3g Crec Pd q).Pr γ ω).Cres = ((QXFinal3.F3g Crec Pd q).P γ).Cres := rfl
  have hK : ((QXFinal3.F3g Crec Pd q).P γ).Ksh = PX.SL.KshS := h.compat.2.2.1.symm
  have hR : ((QXFinal3.F3g Crec Pd q).P γ).Cres = QPConstEx.CresT := h.compat.2.2.2.1.symm
  rw [hDp k, hKp, hδp, hRp, hK, hR]
  have hKs := PX.SL.KshS_pos
  have hθ : QPConstEx.θT ≤ Count.theta0 QPConstEx.KbT := min_le_right _ _
  have hθ0 : Count.theta0 QPConstEx.KbT = 1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3) := by
    simp [Count.theta0, QPConstEx.KbT]
  have hθpos := QPConstEx.θT_pos
  set Dd := ((QXFinal3.F3g Crec Pd q).P γ).Dprev k * ((QXFinal3.F3g Crec Pd q).P γ).δaux
  have hP := h.valid
  have hDd0 : 0 ≤ Dd := mul_nonneg (le_trans zero_le_one (J10Pass.one_le_Dprev _ hP hC k))
    hP.δaux_pos.le
  have hy : PX.SL.KshS * QPConstEx.θT ≤ 1 / (1024 * 27 * 183 ^ 3) := by
    have := mul_le_mul_of_nonneg_left (hθ.trans hθ0.le) hKs.le
    have e : PX.SL.KshS * (1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3)) = 1 / (1024 * 27 * 183 ^ 3) := by
      field_simp
    linarith
  have hx0 : 0 ≤ PX.SL.KshS * Dd := mul_nonneg hKs.le hDd0
  have hxy : PX.SL.KshS * Dd ≤ PX.SL.KshS * QPConstEx.θT :=
    mul_le_mul_of_nonneg_left hD hKs.le
  have hy8 : PX.SL.KshS * QPConstEx.θT ≤ 1 / 8 := hy.trans (by norm_num)
  have hpoly := pow_poly_le (mul_nonneg hKs.le hθpos.le) hy8 n hn
  have hCres : 0 ≤ QPConstEx.CresT := le_trans (by norm_num) QPConstEx.CresT_ge_two
  have hmono : (PX.SL.KshS * Dd) ^ n ≤ (PX.SL.KshS * QPConstEx.θT) ^ n := pow_le_pow_left₀ hx0 hxy n
  have hp5 : 0 ≤ (1 + (n : ℝ)) ^ 5 := by positivity
  have e2 : PX.SL.KshS * ((QXFinal3.F3g Crec Pd q).P γ).Dprev k * ((QXFinal3.F3g Crec Pd q).P γ).δaux =
      PX.SL.KshS * Dd := by rw [mul_assoc]
  rw [e2]
  calc 2 * (QPConstEx.CresT * (1 + (n : ℝ)) ^ 5) * (PX.SL.KshS * Dd) ^ n
      ≤ 2 * QPConstEx.CresT * ((1 + (n : ℝ)) ^ 5 * (PX.SL.KshS * QPConstEx.θT) ^ n) := by
        rw [show 2 * (QPConstEx.CresT * (1 + (n : ℝ)) ^ 5) * (PX.SL.KshS * Dd) ^ n =
          2 * QPConstEx.CresT * ((1 + (n : ℝ)) ^ 5 * (PX.SL.KshS * Dd) ^ n) by ring]
        gcongr
    _ ≤ 2 * QPConstEx.CresT * (243 * (PX.SL.KshS * QPConstEx.θT) ^ 2) := by gcongr
    _ = 486 * QPConstEx.CresT * (PX.SL.KshS * QPConstEx.θT) ^ 2 := by ring
    _ < 1 := hc

end QPBXTCCoinc
namespace QPBXTCCoinc
variable (Crec : QRPC.ConstRec)
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

def PendFloorStmtg (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → ∀ j,
    PendFloor ((QXFinal3.F3g Crec Pd q).Pr γ ω) ((QXFinal3.F3g Crec Pd q).runAt γ ω L j).1

end QPBXTCCoinc
namespace QPBXTCCoinc
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

theorem qOrigStmt_F3g (hc : CresConst) {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ)
    (hF : PendFloorStmtg Crec (Pd := Pd) (q := q) γ) : QOrigStmtg Crec (Pd := Pd) (q := q) γ := by
  intro L ω hω j
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hI := QPFacts.run_inv h hω L j
  have hP : ((QXFinal3.F3g Crec Pd q).Pr γ ω).Valid := SH.withRq_valid _ h.valid
  have hC : 0 ≤ ((QXFinal3.F3g Crec Pd q).Pr γ ω).Cinvt := h.compat.cinvt_nonneg
  exact qOrig_of hP hI.1.wf hI.1.hist hC (twoKDδ_F3g hγ ω _) (hF L ω hω j)
    (cresNum_F3g hc hγ ω _)

theorem treeLink_F3O_floorg (hc : CresConst) {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ)
    (hF : PendFloorStmtg Crec (Pd := Pd) (q := q) γ) : QPBXTCLink.TreeLinkStmtCO (QXFinal3.F3g Crec Pd q) γ (2 / 3) :=
  treeLink_F3Og hγ (qOrigStmt_F3g hc hγ hF)

end QPBXTCCoinc
