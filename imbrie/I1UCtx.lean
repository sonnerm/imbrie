import imbrie.I1FSplit
import imbrie.I1FTens
import imbrie.I1FCalc
import imbrie.I1FEmb
import imbrie.I1FRun

/-!
# I1UCtx: Lemma Ctx in the `Op L` form (worker T4, round I1c, task T4-1, part 1)

Source: `imbrie/i1_structure.md` (IS) 4.3, **Lemma Ctx** ("the gate reads the operator only": two
block forms `K = Σ_y K^{(y)} ⊗ E_y = Σ_{y'} K'^{(y')} ⊗ E'_{y'}` over complete families of rank-one
projectors on `ℋ_c` have the same multiset of blocks, hence the same `𝖲_B`); `formal_run.md` 5.2
l.471–486 ("the sum is over any complete family …"); the interface's clause (b8) `I1FRun.GateOK`,
which quantifies over every `I1FRun.BlockForm` (atomic projectors on `Op L`). Log: `I1U_log.md`.

The abstract core `I1Ctx.blocks_eq` is proved on `Matrix (b × c)`; the bridge to `Op L` was estimated
at 400–600 lines through an orthonormal basis and the tensor factorisation of `Config L`. This file
avoids the factorisation: the gate sum of a block form is read off the operator by a **trace
formula** on `Op L` itself,

  `Σ_{σ,τ ∈ Cfg B} Tr (φ(ad K)(e_{στ}) e_{τσ}) = 2^{|Λ∖(B∪c)|} Σ_y Σ_{a,a'} φ(λ_{y,a} − λ_{y,a'})`

(`gate_trace`), where `e_{στ} = |σ⟩⟨τ|_B ⊗ 1` and `φ(ad K) = calcR` of any resolution of `K`
(frame independent by `I1FCalc.calcR_eq`). The left side depends on `K` only.

* `trace_emb`, `trace_restr_atomic`, `trace_atomic`: `Tr (a ⊗ 1) = 2^{|Λ∖n|} Tr a`; a rank-one
  projector on `n` (`I1FEmb.Atomic`) has `Tr_n = 1`, so `Tr F = 2^{|Λ∖n|}`.
* `sum_eU_conj`: the partial trace `Σ_{σ,τ} e_{στ} Y e_{τσ} = (Tr_n y) 1` for `Y = y ⊗ 1`.
* `eq_zero_of_atomic_mul`: `P y = 0` with `P` rank one on `c` and `y` on `B`, `B ∩ c = ∅`, gives `y = 0`.
* **`gate_trace`** (the formula), **`sum_blocks_eq`** (Lemma Ctx: every `φ`), **`gateSum_eq`**
  (Lemma Ctx for the gate: `𝖲_B` is the same for every block form of `K` over `(B, c)`).

What the paper supplies as hypotheses: `B ∩ c = ∅` (here `c = S ∖ B`). No Hermiticity is used.
Non-degenerate instances: `I1UGate` (one site, and two sites with a context of two labels).
-/

set_option autoImplicit false

noncomputable section

namespace I1UCtx

open Matrix MBL I1FTens I1FCalc I1FEmb I1FRun I1FSplit
open scoped ComplexOrder

variable {L : ℕ}

/-! ## Traces of operators of a set of sites -/

/-- The number of configurations off `n` (`2^{|Λ∖n|}`). -/
def nOut (n : Finset (Fin L)) : ℕ := Fintype.card ({i : Fin L // i ∉ n} → Fin 2)

theorem nOut_pos (n : Finset (Fin L)) : 0 < nOut n := Fintype.card_pos

/-- A sum over configurations of a function of the restriction to `n`. -/
theorem sum_rs {M : Type*} [AddCommMonoid M] (n : Finset (Fin L)) (h : Cfg n → M) :
    ∑ s : Config L, h (rs n s) = nOut n • ∑ σ : Cfg n, h σ := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun j : Fin L => j ∈ n) (fun _ => Fin 2)
  have h1 : ∀ s : Config L, rs n s = (e s).1 := fun _ => rfl
  calc ∑ s : Config L, h (rs n s) = ∑ s : Config L, h (e s).1 := by simp only [h1]
    _ = ∑ p : Cfg n × ({i : Fin L // i ∉ n} → Fin 2), h p.1 := Equiv.sum_comp e (fun p => h p.1)
    _ = ∑ σ : Cfg n, ∑ _x : ({i : Fin L // i ∉ n} → Fin 2), h σ := Fintype.sum_prod_type _
    _ = ∑ σ : Cfg n, nOut n • h σ := by simp only [Finset.sum_const, Finset.card_univ, nOut]
    _ = nOut n • ∑ σ : Cfg n, h σ := (Finset.smul_sum ..).symm

/-- `Tr (a ⊗ 1) = 2^{|Λ∖n|} Tr a`. -/
theorem trace_emb (n : Finset (Fin L)) (a : Matrix (Cfg n) (Cfg n) ℂ) :
    trace (emb n a) = (nOut n : ℂ) * trace a := by
  have h : ∀ s : Config L, emb n a s s = a (rs n s) (rs n s) := fun s => by simp [emb_apply]
  simp only [Matrix.trace, Matrix.diag, h]
  exact (sum_rs n (fun σ => a σ σ)).trans (nsmul_eq_mul _ _)

/-- `(A e_{στ} B)_{ij} = A_{iσ} B_{τj}`. -/
theorem mul_single_mul_apply {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ)
    (σ τ i j : m) : (A * Matrix.single σ τ (1 : ℂ) * B : Matrix m m ℂ) i j = A i σ * B τ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single τ]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (hbj := hk), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **A rank-one projector on `n` has trace one on `ℋ_n`.** -/
theorem trace_restr_atomic {n : Finset (Fin L)} {F : Op L} (hF : Atomic n F) :
    trace (restr n F) = 1 := by
  set f := restr n F with hf
  have hFf : F = emb n f := (emb_restr hF.loc).symm
  have hherm : fᴴ = f := by
    apply emb_injective n
    rw [← star_eq_conjTranspose, ← emb_star, ← hFf, hF.herm]
  have hidem : f * f = f := by
    apply emb_injective n
    rw [← emb_mul, ← hFf, hF.idem]
  have hne : f ≠ 0 := by
    intro h0
    apply hF.ne
    rw [hFf, h0, emb_zero]
  have hmin : ∀ σ τ : Cfg n, ∃ c : ℂ, f * Matrix.single σ τ (1 : ℂ) * f = c • f := by
    intro σ τ
    obtain ⟨c, hc⟩ := hF.min (eU n σ τ) (loc_emb n _)
    refine ⟨c, emb_injective n ?_⟩
    rw [← emb_mul, ← emb_mul, emb_smul, ← hFf]
    exact hc
  choose c hc using hmin
  have hE1 : ∀ σ τ i j, f i σ * f τ j = c σ τ * f i j := by
    intro σ τ i j
    have := congrFun (congrFun (hc σ τ) i) j
    rw [mul_single_mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact this
  have hE2 : ∀ σ τ, f τ σ = c σ τ * trace f := by
    intro σ τ
    have h1 : ∑ i, f i σ * f τ i = ∑ i, c σ τ * f i i :=
      Finset.sum_congr rfl fun i _ => hE1 σ τ i i
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ i, f i σ * f τ i = (f * f) τ σ := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hidem] at h2
    rw [← h2, h1]
    rfl
  have hE3 : ∀ σ τ, f σ σ * f τ τ * trace f = f τ σ * f σ τ := by
    intro σ τ
    rw [hE1 σ τ σ τ, hE2 σ τ]
    ring
  have hcube : trace f * trace f * trace f = trace f := by
    have h1 : ∑ σ, ∑ τ, f σ σ * f τ τ * trace f = ∑ σ, ∑ τ, f τ σ * f σ τ :=
      Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => hE3 σ τ
    have h2 : ∑ σ, ∑ τ, f σ σ * f τ τ * trace f = trace f * trace f * trace f := by
      calc ∑ σ, ∑ τ, f σ σ * f τ τ * trace f = (∑ σ, ∑ τ, f σ σ * f τ τ) * trace f := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_mul]
        _ = trace f * trace f * trace f := by
            rw [← Finset.sum_mul_sum]
            rfl
    have h3 : ∑ σ, ∑ τ, f τ σ * f σ τ = trace f := by
      rw [Finset.sum_comm]
      conv_rhs => rw [← hidem]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← h2, h1, h3]
  have htr : trace f = trace (fᴴ * f) := by rw [hherm, hidem]
  have hne0 : trace f ≠ 0 := by
    intro h0
    rw [htr] at h0
    exact hne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)
  have hnn : 0 ≤ trace f := by
    rw [htr]
    exact (Matrix.posSemidef_conjTranspose_mul_self f).trace_nonneg
  have hsq : trace f * trace f = 1 := by
    apply mul_left_cancel₀ hne0
    rw [← mul_assoc, hcube, mul_one]
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exact h
  · rw [h] at hnn
    norm_num [Complex.le_def] at hnn

/-- **`Tr F = 2^{|Λ∖n|}`** for a rank-one projector on `n`. -/
theorem trace_atomic {n : Finset (Fin L)} {F : Op L} (hF : Atomic n F) :
    trace F = (nOut n : ℂ) := by
  rw [← emb_restr hF.loc, trace_emb, trace_restr_atomic hF, mul_one]

/-- **The partial trace over `n`**: `Σ_{σ,τ} e_{στ} Y e_{τσ} = (Tr_n y) 1` for `Y = y ⊗ 1`. -/
theorem sum_eU_conj {n : Finset (Fin L)} {Y : Op L} (hY : Loc n Y) :
    ∑ σ, ∑ τ, eU n σ τ * Y * eU n τ σ = trace (restr n Y) • (1 : Op L) := by
  have h1 : ∀ σ τ, eU n σ τ * Y * eU n τ σ = restr n Y τ τ • eU n σ σ := by
    intro σ τ
    conv_lhs => rw [← emb_restr hY]
    unfold eU
    rw [emb_mul, emb_mul, Matrix.single_mul_mul_single, one_mul, mul_one, ← emb_smul,
      Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [h1]
  rw [← sum_eU_diag n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_smul]
  rfl

/-- **Cancellation**: `P y = 0` with `P` rank one on `c` and `y` on `B`, `B ∩ c = ∅`, gives `y = 0`. -/
theorem eq_zero_of_atomic_mul {B c : Finset (Fin L)} {P y : Op L} (hP : Atomic c P)
    (hy : Loc B y) (hd : Disjoint B c) (h : P * y = 0) : y = 0 := by
  have hc : ∀ σ τ : Cfg c, Commute y (eU c τ σ) := fun σ τ => hy.commute (loc_emb c _) hd
  have h1 : ∑ σ, ∑ τ, eU c σ τ * (P * y) * eU c τ σ = y := by
    have h2 : ∀ σ τ, eU c σ τ * (P * y) * eU c τ σ = eU c σ τ * P * eU c τ σ * y := by
      intro σ τ
      rw [← mul_assoc (eU c σ τ) P y, mul_assoc (eU c σ τ * P) y, (hc σ τ).eq, ← mul_assoc]
    simp only [h2, ← Finset.sum_mul]
    rw [sum_eU_conj hP.loc, trace_restr_atomic hP, one_smul, one_mul]
  calc y = ∑ σ, ∑ τ, eU c σ τ * (P * y) * eU c τ σ := h1.symm
    _ = 0 := by simp [h]

/-! ## The trace formula for the gate sum of a block form -/

/-- Reordering a fourfold sum. -/
theorem sum4_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

section BF
variable {B c : Finset (Fin L)} {K : Op L}

/-- The resolution of a block form: `Q (y, a) = F_{y,a} E_y` (`I1FSplit.blockRes`). -/
def bfQ (bf : BlockForm B c K) (p : Cfg c × Cfg B) : Op L := bf.F p.1 p.2 * bf.E p.1

/-- Its eigenvalues `λ (y, a) = λ_{y,a}`. -/
def bfLam (bf : BlockForm B c K) (p : Cfg c × Cfg B) : ℝ := bf.lam p.1 p.2

theorem bfQ_isRes (bf : BlockForm B c K) (hd : Disjoint B c) : IsRes (bfQ bf) :=
  (blockRes bf hd).1

theorem resOp_bf (bf : BlockForm B c K) (hd : Disjoint B c) : resOp (bfQ bf) (bfLam bf) = K :=
  (blockRes bf hd).2.2.symm

/-- `Q_p X Q_q = F_p X F_q (E_p E_q)` for `X` commuting with the contexts. -/
theorem bfQ_mul_mul (bf : BlockForm B c K) (hd : Disjoint B c) {X : Op L}
    (hX : ∀ y, Commute (bf.E y) X) (p q : Cfg c × Cfg B) :
    bfQ bf p * X * bfQ bf q =
      bf.F p.1 p.2 * X * bf.F q.1 q.2 * (bf.E p.1 * bf.E q.1) := by
  have hEF : Commute (bf.E p.1) (bf.F q.1 q.2) :=
    (bf.E_atomic p.1).loc.commute (bf.F_atomic q.1 q.2).loc hd.symm
  unfold bfQ
  calc bf.F p.1 p.2 * bf.E p.1 * X * (bf.F q.1 q.2 * bf.E q.1)
      = bf.F p.1 p.2 * (bf.E p.1 * X) * (bf.F q.1 q.2 * bf.E q.1) := by
        rw [mul_assoc (bf.F p.1 p.2)]
    _ = bf.F p.1 p.2 * (X * bf.E p.1) * (bf.F q.1 q.2 * bf.E q.1) := by rw [(hX p.1).eq]
    _ = bf.F p.1 p.2 * X * ((bf.E p.1 * bf.F q.1 q.2) * bf.E q.1) := by simp only [mul_assoc]
    _ = bf.F p.1 p.2 * X * ((bf.F q.1 q.2 * bf.E p.1) * bf.E q.1) := by rw [hEF.eq]
    _ = bf.F p.1 p.2 * X * bf.F q.1 q.2 * (bf.E p.1 * bf.E q.1) := by simp only [mul_assoc]

/-- The trace pairing of two members of the resolution through the matrix units of `B`. -/
theorem pair_trace (bf : BlockForm B c K) (hd : Disjoint B c) (p q : Cfg c × Cfg B) :
    ∑ σ, ∑ τ, trace (bfQ bf p * eU B σ τ * bfQ bf q * eU B τ σ) =
      if p.1 = q.1 then (nOut (B ∪ c) : ℂ) else 0 := by
  have hEX : ∀ y σ τ, Commute (bf.E y) (eU B σ τ) := fun y σ τ =>
    (bf.E_atomic y).loc.commute (loc_emb B _) hd.symm
  have h1 : ∀ σ τ, bfQ bf p * eU B σ τ * bfQ bf q * eU B τ σ =
      bf.F p.1 p.2 * (eU B σ τ * bf.F q.1 q.2 * eU B τ σ) * (bf.E p.1 * bf.E q.1) := by
    intro σ τ
    rw [bfQ_mul_mul bf hd (fun y => hEX y σ τ) p q]
    have hc : Commute (bf.E p.1 * bf.E q.1) (eU B τ σ) := (hEX p.1 τ σ).mul_left (hEX q.1 τ σ)
    rw [mul_assoc _ (bf.E p.1 * bf.E q.1), hc.eq]
    simp only [mul_assoc]
  simp only [h1]
  have h2 : ∑ σ, ∑ τ, trace (bf.F p.1 p.2 * (eU B σ τ * bf.F q.1 q.2 * eU B τ σ) *
      (bf.E p.1 * bf.E q.1)) =
      trace (bf.F p.1 p.2 * (∑ σ, ∑ τ, eU B σ τ * bf.F q.1 q.2 * eU B τ σ) *
        (bf.E p.1 * bf.E q.1)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  rw [h2, sum_eU_conj (bf.F_atomic q.1 q.2).loc, trace_restr_atomic (bf.F_atomic q.1 q.2),
    one_smul, mul_one]
  by_cases hpq : p.1 = q.1
  · rw [← hpq, bf.E_res.idem, ite_eq_left rfl]
    exact trace_atomic ((bf.F_atomic p.1 p.2).mul (bf.E_atomic p.1) hd)
  · rw [bf.E_res.orth _ _ hpq, mul_zero, Matrix.trace_zero, ite_eq_right hpq]

/-- **The trace formula.** `Σ_{σ,τ} Tr (φ(ad K)(e_{στ}) e_{τσ}) = 2^{|Λ∖(B∪c)|} Σ_y Σ_{a,a'}
φ(λ_{y,a} − λ_{y,a'})` for every block form of `K` over `(B, c)`. -/
theorem gate_trace (bf : BlockForm B c K) (hd : Disjoint B c) (φ : ℝ → ℂ) :
    ∑ σ, ∑ τ, trace (calcR (bfQ bf) (bfLam bf) φ (eU B σ τ) * eU B τ σ) =
      (nOut (B ∪ c) : ℂ) * ∑ y, ∑ a, ∑ a', φ (bf.lam y a - bf.lam y a') := by
  have h1 : ∀ σ τ, trace (calcR (bfQ bf) (bfLam bf) φ (eU B σ τ) * eU B τ σ) =
      ∑ p, ∑ q, φ (bfLam bf p - bfLam bf q) *
        trace (bfQ bf p * eU B σ τ * bfQ bf q * eU B τ σ) := by
    intro σ τ
    unfold calcR
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  calc ∑ σ, ∑ τ, trace (calcR (bfQ bf) (bfLam bf) φ (eU B σ τ) * eU B τ σ)
      = ∑ σ, ∑ τ, ∑ p, ∑ q, φ (bfLam bf p - bfLam bf q) *
          trace (bfQ bf p * eU B σ τ * bfQ bf q * eU B τ σ) := by simp only [h1]
    _ = ∑ p, ∑ q, ∑ σ, ∑ τ, φ (bfLam bf p - bfLam bf q) *
          trace (bfQ bf p * eU B σ τ * bfQ bf q * eU B τ σ) := by exact sum4_comm _
    _ = ∑ p, ∑ q, φ (bfLam bf p - bfLam bf q) *
          (if p.1 = q.1 then (nOut (B ∪ c) : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← pair_trace bf hd p q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
    _ = (nOut (B ∪ c) : ℂ) * ∑ y, ∑ a, ∑ a', φ (bf.lam y a - bf.lam y a') := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [ite_eq_left rfl]
          simp only [bfLam]
          ring
        · intro y' _ hy'
          refine Finset.sum_eq_zero fun a' _ => ?_
          rw [ite_eq_right (Ne.symm hy'), mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h

/-- **Lemma Ctx (`Op L` form).** Two block forms of one operator over `(B, c)`, `B ∩ c = ∅`, have the
same `Σ_y Σ_{a,a'} φ(λ_{y,a} − λ_{y,a'})` for every `φ`. -/
theorem sum_blocks_eq (bf bf' : BlockForm B c K) (hd : Disjoint B c) (φ : ℝ → ℂ) :
    ∑ y, ∑ a, ∑ a', φ (bf.lam y a - bf.lam y a') =
      ∑ y, ∑ a, ∑ a', φ (bf'.lam y a - bf'.lam y a') := by
  have h1 := gate_trace bf hd φ
  have h2 := gate_trace bf' hd φ
  have hcalc : ∀ X, calcR (bfQ bf) (bfLam bf) φ X = calcR (bfQ bf') (bfLam bf') φ X := fun X =>
    calcR_eq (bfQ_isRes bf hd) (bfQ_isRes bf' hd) _ _
      ((resOp_bf bf hd).trans (resOp_bf bf' hd).symm) φ X
  simp only [hcalc] at h1
  have hN : (nOut (B ∪ c) : ℂ) ≠ 0 := by exact_mod_cast (nOut_pos _).ne'
  exact mul_left_cancel₀ hN (h1.symm.trans h2)

/-- The gate sum through the full double sum: `𝖲 = Σ_y Σ_{a,a'} f_p((λ_{y,a} − λ_{y,a'})/g) − M d f_p(0)`. -/
theorem gateSum_eq_full (p : ℕ) (g : ℝ) (lam : Cfg c → Cfg B → ℝ) :
    I1Gate.gateSum p g lam =
      (∑ y, ∑ a, ∑ a', I1Gate.fp p ((lam y a - lam y a') / g)) -
        ∑ _y : Cfg c, ∑ _a : Cfg B, I1Gate.fp p 0 := by
  unfold I1Gate.gateSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, zero_div]
  ring

/-- **Lemma Ctx for the gate**: every block form of `K` over `(B, c)` gives the same `𝖲_B`. -/
theorem gateSum_eq (bf bf' : BlockForm B c K) (hd : Disjoint B c) (p : ℕ) (g : ℝ) :
    I1Gate.gateSum p g bf.lam = I1Gate.gateSum p g bf'.lam := by
  rw [gateSum_eq_full, gateSum_eq_full]
  apply congrArg (· - _)
  have h := sum_blocks_eq bf bf' hd (fun x => (I1Gate.fp p (x / g) : ℂ))
  exact_mod_cast h

/-- **The gate of a core is the gate of any one of its block forms**: if `χ = ϑ(𝖲)` for one block form,
`χ = ϑ(𝖲)` for all (so `GateOK` holds). -/
theorem gateOK_of_one (par : Params) (P : Core L) (hd : Disjoint P.B (P.S \ P.B))
    (bf : BlockForm P.B (P.S \ P.B) P.K)
    (h : P.χ = par.ϑ (I1Gate.gateSum (pGate P.B (P.S \ P.B)) P.g bf.lam)) : GateOK par P := by
  intro bf'
  rw [h, gateSum_eq bf bf' hd]

end BF

end I1UCtx
