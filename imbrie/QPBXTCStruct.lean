import imbrie.QPBXTCStopRule
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsTag
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXYKerK
import imbrie.QPBXW1

/-! # QPBXTCStruct · STRUCT over the connector-exposing terms (TERMS-C, C1)

Row C1 of `BX_workorder5_termsC.md` §2: `QPBXTC.StructStmtC (YRuleF3C P q γ) Kst` with an explicit
constant `Kst`.

**Route.** Y1's route through the shadow `toL`.
* §1 Generic: a numerator is bounded by `numCost d ‖X‖` (`numCost d = 2 Σ|s|`); the shell step
  `‖shellHom c κ (cmp S z z' Y)‖ ≤ |c| |κ(z, z')| ‖Y‖` under block-constancy of `κ`; the unary
  steps; the rows of `toL` (`rowsAll_toL_*`).
* §2 `struct_main`: by induction on a labeled term `τ` whose shell nodes satisfy an abstract tag
  predicate `Sh`: `‖lEvalC τ‖ ≤ wN K (toL τ) · rowsAll (toL τ)`.
* §3 The shell tag at a run state: the divided-difference factor `kz` is at most `Kd · rows`
  (`DDb`), is constant on the principal block (`kz_const`), and so are the reading points of the
  numerators (`zeta_const`); `numCost` per shape.
* §4 Run tags: every shell of `texCW` is `sinfo` of a run state with `kz`/`numD` of that state
  (`rt_texCW`), transported through `labelingsC`.
* §5 `struct_F3`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW QPBXW QPT2Cat QPT2Cover QPBXT

namespace QPBXTCStruct

open QPBXTC CLEx

variable {L : ℕ}

/-! ## 1. Generic estimates -/

/-- The cost `2 Σ |s|` of a numerator datum. -/
def numCost (d : NumD L) : ℝ := 2 * (d.map fun p => |p.1|).sum

theorem numCost_nonneg (d : NumD L) : 0 ≤ numCost d := by
  unfold numCost
  have : 0 ≤ (d.map fun p => |p.1|).sum :=
    List.sum_nonneg (by
      intro x hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg _)
  linarith

/-- **A numerator is bounded by its cost times the norm of the operator.** -/
theorem abs_numV_le (d : NumD L) (X : Op L) (u v : Config L) :
    |numV d X u v| ≤ numCost d * ‖X‖ := by
  induction d with
  | nil => simp [numV, numCost]
  | cons p d ih =>
      have hent : ∀ w : Config L, |(X w w).re| ≤ ‖X‖ := fun w =>
        (Complex.abs_re_le_norm _).trans (QPM1.norm_entry_le _ _ _)
      have hX := norm_nonneg X
      have h1 : |p.1 * ((X (p.2 u) (p.2 u)).re - (X (p.2 v) (p.2 v)).re)| ≤ 2 * |p.1| * ‖X‖ := by
        rw [abs_mul]
        have h2 := abs_sub ((X (p.2 u) (p.2 u)).re) ((X (p.2 v) (p.2 v)).re)
        have h3 := hent (p.2 u)
        have h4 := hent (p.2 v)
        have : |(X (p.2 u) (p.2 u)).re - (X (p.2 v) (p.2 v)).re| ≤ 2 * ‖X‖ := by linarith
        calc |p.1| * |(X (p.2 u) (p.2 u)).re - (X (p.2 v) (p.2 v)).re| ≤ |p.1| * (2 * ‖X‖) := by
              gcongr
          _ = _ := by ring
      simp only [numV, numCost, List.map_cons, List.sum_cons] at ih ⊢
      have h5 := abs_add_le (p.1 * ((X (p.2 u) (p.2 u)).re - (X (p.2 v) (p.2 v)).re))
        (d.map fun p => p.1 * ((X (p.2 u) (p.2 u)).re - (X (p.2 v) (p.2 v)).re)).sum
      rw [mul_add, add_mul]
      linarith

/-- The numerator only reads its reading points. -/
theorem numV_congr (d : NumD L) (X : Op L) (u v u' v' : Config L)
    (h : ∀ p ∈ d, p.2 u = p.2 u' ∧ p.2 v = p.2 v') : numV d X u v = numV d X u' v' := by
  unfold numV
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [(h p hp).1, (h p hp).2]

/-- **The shell step** (as `QPBXW1.hLocalWeight`): the kernel is constant on the label block. -/
theorem norm_shell_le (c : ℝ) (κ : Config L → Config L → ℝ) (S : Finset (Fin L)) (z z' : Config L)
    (Y : Op L) (hk : ∀ u v, Agree S z u → Agree S z' v → κ u v = κ z z') :
    ‖QPBXMono.shellHom c κ (cmp S z z' Y)‖ ≤ |c| * |κ z z'| * ‖Y‖ := by
  set X := cmp S z z' Y with hX
  have hc : ‖X‖ ≤ ‖Y‖ := QPBXBlk.norm_cmp_le _ _ _ _
  show ‖((c : ℝ) : ℂ) • PX.antisym (Matrix.of fun u v => (κ u v : ℂ) * X u v)‖ ≤ _
  have e : (Matrix.of fun u v => (κ u v : ℂ) * X u v) = ((κ z z' : ℝ) : ℂ) • X := by
    ext u v
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hX]
    rw [QPBXBlk.cmp_apply]
    by_cases h1 : Agree S z u
    · by_cases h2 : Agree S z' v
      · simp [hk u v h1 h2]
      · simp [h2]
    · simp [h1]
  have e2 : PX.antisym (((κ z z' : ℝ) : ℂ) • X) = ((κ z z' : ℝ) : ℂ) • PX.antisym X := by
    unfold PX.antisym
    rw [Matrix.conjTranspose_smul, show star ((κ z z' : ℝ) : ℂ) = ((κ z z' : ℝ) : ℂ) by simp,
      ← smul_sub, smul_comm]
  rw [e, e2, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  calc |c| * (|κ z z'| * ‖PX.antisym X‖) ≤ |c| * (|κ z z'| * ‖Y‖) := by
        gcongr; exact (QPBXW1.norm_antisym_le' X).trans hc
    _ = _ := by ring

/-- The unary steps other than the shell. -/
theorem norm_unary_le (k : UKind L) (hk : ∀ σ c κ n cs, k ≠ .shell σ c κ n cs) (z z' : Config L)
    (X : Op L) : ‖UKind.op k X‖ ≤ QPBXW2.kB k z z' * ‖X‖ := by
  cases k with
  | pinch =>
      simp only [UKind.op, QPBXW2.kB, one_mul]
      exact QPBXW1.norm_pinch_le' X
  | offd =>
      simp only [UKind.op, QPBXW2.kB]
      have := norm_sub_le X (PX.pinch X)
      have := QPBXW1.norm_pinch_le' X
      linarith
  | conj T =>
      simp only [UKind.op, QPBXW2.kB]
      calc ‖T * X * star T‖ ≤ ‖T * X‖ * ‖star T‖ := norm_mul_le _ _
        _ ≤ ‖T‖ * ‖X‖ * ‖star T‖ := by gcongr; exact norm_mul_le _ _
        _ = ‖T‖ * ‖star T‖ * ‖X‖ := by ring
  | note m =>
      simp only [UKind.op, QPBXW2.kB, one_mul]; exact le_rfl
  | shell σ c κ n cs => exact absurd rfl (hk σ c κ n cs)

/-! ## 2. Rows of the shadow and the induction -/

section Rows
variable (plusAt : ℕ → Config L) (val : KRow → ℝ)

/-- The rows factor of a shell node at its label pair. -/
def Rw (σ : SInfo L) (z z' : Config L) : ℝ :=
  ((mtrans val (krows σ plusAt z z')).map fun h => rowF σ.δ (val h)).prod

theorem rowF_nonneg (δ x : ℝ) : 0 ≤ rowF δ x :=
  inv_nonneg.2 (le_trans (abs_nonneg x) (le_max_left _ _))

theorem Rw_nonneg (σ : SInfo L) (z z' : Config L) : 0 ≤ Rw plusAt val σ z z' :=
  List.prod_nonneg (by
    intro x hx
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hx
    exact rowF_nonneg _ _)

theorem rowsAll_opq (e : TEx L) : QPBXY.rowsAll plusAt val (.opq e) = 1 := by
  simp [QPBXY.rowsAll, shellRows]

theorem rowsAll_un (k : UKind L) (hk : ∀ σ c κ n cs, k ≠ .shell σ c κ n cs) (S : Finset (Fin L))
    (z z' : Config L) (a : LEx L) :
    QPBXY.rowsAll plusAt val (.un k S z z' a) = QPBXY.rowsAll plusAt val a := by
  cases k with
  | shell σ c κ n cs => exact absurd rfl (hk σ c κ n cs)
  | _ => simp [QPBXY.rowsAll, shellRows]

theorem rowsAll_word (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) (m : ℕ)
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → LEx L) :
    QPBXY.rowsAll plusAt val (.word c S0 z0 z0' a0 m S z z' as) =
      QPBXY.rowsAll plusAt val a0 * ∏ k, QPBXY.rowsAll plusAt val (as k) := by
  simp only [QPBXY.rowsAll, shellRows, List.map_append, List.prod_append, List.map_flatten,
    List.prod_flatten, List.map_ofFn, List.prod_ofFn]
  rfl

theorem rowsAll_toL_shell (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ)
    (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L)
    (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L) :
    QPBXY.rowsAll plusAt val (toL (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as)) =
      QPBXY.rowsAll plusAt val (toL a0) * Rw plusAt val σ z0 z0' *
        ∏ k, QPBXY.rowsAll plusAt val (toL (as k)) := by
  simp only [toL, QPBXY.rowsAll, shellRows, List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Rw, mul_one, List.map_flatten,
    List.prod_flatten, List.map_ofFn, List.prod_ofFn]
  rfl

end Rows

/-! ## The induction -/

/-- The tag predicate of the nodes of a labeled term: no old-style shell nodes; every shell node
has its principal slot on `σ.S` and satisfies the predicate `Sh` on its data. -/
def CLT (Sh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop) :
    CLEx L → Prop
  | .opq _ => True
  | .un k _ _ _ a => (∀ σ c κ n cs, k ≠ .shell σ c κ n cs) ∧ CLT Sh a
  | .word _ _ _ _ a0 _ _ _ _ as => CLT Sh a0 ∧ ∀ k, CLT Sh (as k)
  | .shell σ _ κ0 S0 _ _ a0 _ nums _ _ _ as =>
      (S0 = σ.S ∧ Sh σ κ0 _ nums) ∧ CLT Sh a0 ∧ ∀ k, CLT Sh (as k)

/-- **What a shell tag must give** (the kernel at a principal label): the divided-difference factor
times the costs of the numerators is at most `K 2^n` times the rows of the shell, and the factor and
the reading points of the numerators are constant on the principal block. -/
def ShKer (plusAt : ℕ → Config L) (val : KRow → ℝ) (K : ℝ) (σ : SInfo L)
    (κ0 : Config L → Config L → ℝ) (n : ℕ) (nums : Fin n → NumD L) : Prop :=
  (∀ z z', |κ0 z z'| * ∏ k, numCost (nums k) ≤ K * 2 ^ n * Rw plusAt val σ z z') ∧
  (∀ z z' u v, Agree σ.S z u → Agree σ.S z' v → κ0 u v = κ0 z z') ∧
  (∀ k, ∀ p ∈ nums k, ∀ z u, Agree σ.S z u → p.2 u = p.2 z)

theorem nodeN_ns (K : ℝ) (k : UKind L) (hk : ∀ σ c κ n cs, k ≠ .shell σ c κ n cs) (z z' : Config L) :
    QPBXY.nodeN K k z z' = QPBXW2.kB k z z' := by
  cases k with
  | shell σ c κ n cs => exact absurd rfl (hk σ c κ n cs)
  | _ => rfl

theorem word_step {m : ℕ} (c : ℝ) (A0 : Op L) (φ : Fin m → Op L) (b0 : ℝ) (b : Fin m → ℝ)
    (h0 : ‖A0‖ ≤ b0) (h : ∀ k, ‖φ k‖ ≤ b k) :
    ‖((c : ℝ) : ℂ) • QPBXMono.G A0 φ‖ ≤ |c| * 2 ^ m * b0 * ∏ k, b k := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hG := QPBXW1.norm_G_le A0 φ
  have hprod : ∏ k : Fin m, ‖φ k‖ ≤ ∏ k : Fin m, b k :=
    Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (fun k _ => h k)
  have hp2 : 0 ≤ ∏ k : Fin m, ‖φ k‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hb0 : 0 ≤ b0 := (norm_nonneg _).trans h0
  calc |c| * ‖QPBXMono.G A0 φ‖ ≤ |c| * (2 ^ m * ‖A0‖ * ∏ k : Fin m, ‖φ k‖) := by gcongr
    _ ≤ |c| * (2 ^ m * b0 * ∏ k : Fin m, b k) := by
        have : (0 : ℝ) ≤ 2 ^ m := by positivity
        gcongr
    _ = _ := by ring

theorem wN_toL_shell (K : ℝ) (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ)
    (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L)
    (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L) :
    QPBXY.wN K (toL (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as)) =
      2 ^ n * |c| * K * QPBXY.wN K (toL a0) * ∏ k, QPBXY.wN K (toL (as k)) := by
  simp only [toL, QPBXY.wN, QPBXY.nodeN, QPBXY.connN, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one, abs_one, one_mul]
  ring

/-- **STRUCT for one labeled term** (`‖lEvalC τ‖ ≤ wN K (toL τ) · rowsAll (toL τ)`). -/
theorem struct_main (plusAt : ℕ → Config L) (val : KRow → ℝ) (K : ℝ)
    (Sh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop)
    (hSh : ∀ σ κ0 n nums, Sh σ κ0 n nums → ShKer plusAt val K σ κ0 n nums) :
    ∀ τ : CLEx L, CLT Sh τ →
      ‖lEvalC τ‖ ≤ QPBXY.wN K (toL τ) * QPBXY.rowsAll plusAt val (toL τ) := by
  intro τ
  induction τ with
  | opq e =>
      intro _
      simp [lEvalC, toL, CEx.ceval, QPBXY.wN, rowsAll_opq]
  | un k S z z' a ih =>
      rintro ⟨hk, ha⟩
      have h1 := norm_unary_le k hk z z' (cmp S z z' (lEvalC a))
      have h2 : ‖cmp S z z' (lEvalC a)‖ ≤ ‖lEvalC a‖ := QPBXBlk.norm_cmp_le _ _ _ _
      have h3 := ih ha
      have hkB : 0 ≤ QPBXW2.kB k z z' := by
        have := norm_nonneg (UKind.op k (cmp S z z' (lEvalC a)))
        cases k with
        | pinch => simp [QPBXW2.kB]
        | offd => simp [QPBXW2.kB]
        | conj T => simp only [QPBXW2.kB]; positivity
        | note m => simp [QPBXW2.kB]
        | shell σ c κ n cs => exact absurd rfl (hk σ c κ n cs)
      show ‖UKind.op k (cmp S z z' (lEvalC a))‖ ≤
        QPBXY.wN K (.un k S z z' (toL a)) * QPBXY.rowsAll plusAt val (.un k S z z' (toL a))
      rw [rowsAll_un plusAt val k hk, QPBXY.wN, nodeN_ns K k hk]
      calc ‖UKind.op k (cmp S z z' (lEvalC a))‖ ≤ QPBXW2.kB k z z' * ‖cmp S z z' (lEvalC a)‖ := h1
        _ ≤ QPBXW2.kB k z z' * ‖lEvalC a‖ := by gcongr
        _ ≤ QPBXW2.kB k z z' * (QPBXY.wN K (toL a) * QPBXY.rowsAll plusAt val (toL a)) := by gcongr
        _ = _ := by ring
  | word c S0 z0 z0' a0 m S z z' as ih0 ih =>
      rintro ⟨h0, hs⟩
      have hw := word_step c (cmp S0 z0 z0' (lEvalC a0))
        (fun k => cmp (S k) (z k) (z' k) (lEvalC (as k)))
        (QPBXY.wN K (toL a0) * QPBXY.rowsAll plusAt val (toL a0))
        (fun k => QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k)))
        ((QPBXBlk.norm_cmp_le _ _ _ _).trans (ih0 h0))
        (fun k => (QPBXBlk.norm_cmp_le _ _ _ _).trans (ih k (hs k)))
      show ‖((c : ℝ) : ℂ) • QPBXMono.G _ _‖ ≤ QPBXY.wN K (toL (.word c S0 z0 z0' a0 m S z z' as)) *
        QPBXY.rowsAll plusAt val (toL (.word c S0 z0 z0' a0 m S z z' as))
      refine hw.trans (le_of_eq ?_)
      simp only [toL, QPBXY.wN, rowsAll_word, Finset.prod_mul_distrib]
      ring
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ih =>
      rintro ⟨⟨hS0, hsh⟩, h0, hs⟩
      subst hS0
      obtain ⟨hbound, hconst, hzeta⟩ := hSh _ _ _ _ hsh
      have hc2 := ih0 h0
      have hcs : ∀ k, ‖cmp (S k) (z k) (z' k) (lEvalC (as k))‖ ≤
          QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k)) :=
        fun k => (QPBXBlk.norm_cmp_le _ _ _ _).trans (ih k (hs k))
      obtain ⟨κ, hκdef⟩ : ∃ κ : Config L → Config L → ℝ,
          κ = κ0 * ∏ k, numF (nums k) (cmp (S k) (z k) (z' k) (lEvalC (as k))) := ⟨_, rfl⟩
      have hκ : ∀ u v, Agree σ.S z0 u → Agree σ.S z0' v → κ u v = κ z0 z0' := by
        intro u v hu hv
        simp only [hκdef, Pi.mul_apply, Finset.prod_apply, numF]
        have hp : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            numV (nums k) (cmp (S k) (z k) (z' k) (lEvalC (as k))) u v =
              numV (nums k) (cmp (S k) (z k) (z' k) (lEvalC (as k))) z0 z0' :=
          fun k _ => numV_congr _ _ _ _ _ _ fun p hp =>
            ⟨hzeta k p hp z0 u hu, hzeta k p hp z0' v hv⟩
        rw [hconst z0 z0' u v hu hv, Finset.prod_congr rfl hp]
      have step := norm_shell_le c κ σ.S z0 z0' (lEvalC a0) hκ
      have hκv : |κ z0 z0'| ≤ |κ0 z0 z0'| * ∏ k, (numCost (nums k) *
          (QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k)))) := by
        simp only [hκdef, Pi.mul_apply, Finset.prod_apply, numF]
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ => abs_nonneg _)
          fun k _ => (abs_numV_le _ _ _ _).trans ?_) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (hcs k) (numCost_nonneg _)
      have hb := hbound z0 z0'
      have hBk : ∀ k, 0 ≤ QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k)) :=
        fun k => (norm_nonneg _).trans (ih k (hs k))
      have hpr : 0 ≤ ∏ k, (QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k))) :=
        Finset.prod_nonneg fun k _ => hBk k
      have hw0 : 0 ≤ QPBXY.wN K (toL a0) * QPBXY.rowsAll plusAt val (toL a0) :=
        (norm_nonneg _).trans hc2
      have hnc : 0 ≤ ∏ k, numCost (nums k) := Finset.prod_nonneg fun k _ => numCost_nonneg _
      show ‖QPBXMono.shellHom c (κ0 * ∏ k, numF (nums k) (cmp (S k) (z k) (z' k) (lEvalC (as k))))
          (cmp σ.S z0 z0' (lEvalC a0))‖ ≤ _
      rw [← hκdef, wN_toL_shell, rowsAll_toL_shell]
      have hprod_eq : ∏ k, (numCost (nums k) *
          (QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k)))) =
          (∏ k, numCost (nums k)) *
            ∏ k, (QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k))) :=
        Finset.prod_mul_distrib
      have hprodW : ∏ k, (QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k))) =
          (∏ k, QPBXY.wN K (toL (as k))) * ∏ k, QPBXY.rowsAll plusAt val (toL (as k)) :=
        Finset.prod_mul_distrib
      calc ‖QPBXMono.shellHom c κ (cmp σ.S z0 z0' (lEvalC a0))‖ ≤ |c| * |κ z0 z0'| * ‖lEvalC a0‖ :=
            step
        _ ≤ |c| * (|κ0 z0 z0'| * ((∏ k, numCost (nums k)) *
              ∏ k, (QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k))))) *
            (QPBXY.wN K (toL a0) * QPBXY.rowsAll plusAt val (toL a0)) := by
            rw [← hprod_eq]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hκv (abs_nonneg _)) hc2 (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _)
                (Finset.prod_nonneg fun k _ => mul_nonneg (numCost_nonneg _) (hBk k))))
        _ ≤ |c| * (K * 2 ^ n * Rw plusAt val σ z0 z0' *
              ∏ k, (QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k)))) *
            (QPBXY.wN K (toL a0) * QPBXY.rowsAll plusAt val (toL a0)) := by
            have : |κ0 z0 z0'| * ((∏ k, numCost (nums k)) *
                ∏ k, (QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k)))) ≤
                K * 2 ^ n * Rw plusAt val σ z0 z0' *
                  ∏ k, (QPBXY.wN K (toL (as k)) * QPBXY.rowsAll plusAt val (toL (as k))) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hb hpr
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (abs_nonneg _)) hw0
        _ = _ := by
            rw [hprodW]
            ring

/-! ## 3. The shell tag at a state -/

section ShellTag
variable (X : State L) (i : X.ord.idx)

/-- The reading points of a numerator depend on the configuration only on the window. -/
theorem zeta_const (a : X.aIdx) (l r : ℕ) (u u' : Config L)
    (h : ∀ s ∈ wd X i l r, u s = u' s) : zeta X i a l r u' = zeta X i a l r u := by
  unfold zeta QLShell.zc
  funext s
  by_cases h1 : s ∈ X.part.phys (X.atom a).book <;> by_cases h2 : s ∈ wd X i l r
  · simp [MBL.splice, h1, h2, h s h2]
  · simp [MBL.splice, h1, h2]
  · simp [MBL.splice, h1]
  · simp [MBL.splice, h1]

theorem gap_loc (l r : ℕ) (u v u' v' : Config L)
    (h : ∀ s ∈ wd X i l r, u s = u' s ∧ v s = v' s) :
    (Weak.frame X i).gap l r (Transfer.enc X.part u') (Transfer.enc X.part v') =
      (Weak.frame X i).gap l r (Transfer.enc X.part u) (Transfer.enc X.part v) := by
  unfold PV.Frame.gap
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Δ_wd X i a l r u' v', Δ_wd X i a l r u v,
    zeta_const X i a l r u u' (fun s hs => (h s hs).1),
    zeta_const X i a l r v v' (fun s hs => (h s hs).2)]

/-- **`kz` is constant on the principal block.** -/
theorem kz_const (P : Params) (t : ShellIx X.aIdx) (u v u' v' : Config L)
    (h : ∀ s ∈ QLWin.winS X.part (X.ord.entry i).book (QLWin.dl t) (QLWin.dr t),
      u s = u' s ∧ v s = v' s) : kz P X i t u v = kz P X i t u' v' := by
  have key : ∀ l r, l ≤ QLWin.dl t → r ≤ QLWin.dr t →
      (Weak.frame X i).gap l r (Transfer.enc X.part u') (Transfer.enc X.part v') =
        (Weak.frame X i).gap l r (Transfer.enc X.part u) (Transfer.enc X.part v) :=
    fun l r hl hr => gap_loc X i l r u v u' v' (fun s hs => h s (QPBXR1.winS_mono _ _ hl hr hs))
  cases t with
  | base =>
      simp only [kz]
      rw [key 0 0 (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | oneL l a =>
      simp only [kz]
      rw [key (l + 1) 0 (by simp [QLWin.dl]) (by simp [QLWin.dr]),
        key l 0 (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | oneR r a =>
      simp only [kz]
      rw [key 0 (r + 1) (by simp [QLWin.dl]) (by simp [QLWin.dr]),
        key 0 r (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | mixD l r a =>
      simp only [kz]
      rw [key (l + 1) (r + 1) (by simp [QLWin.dl]) (by simp [QLWin.dr]),
        key (l + 1) r (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | mixBC l r a b =>
      simp only [kz]
      rw [key (l + 1) (r + 1) (by simp [QLWin.dl]) (by simp [QLWin.dr]),
        key l r (by simp [QLWin.dl]) (by simp [QLWin.dr]),
        key l (r + 1) (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | mixBE l r a b =>
      simp only [kz]
      rw [key (l + 1) r (by simp [QLWin.dl]) (by simp [QLWin.dr]),
        key (l + 1) (r + 1) (by simp [QLWin.dl]) (by simp [QLWin.dr]),
        key l r (by simp [QLWin.dl]) (by simp [QLWin.dr])]

/-- Every reading point of a numerator is a `zeta` at depths inside the principal window. -/
theorem numD_spec (t : ShellIx X.aIdx) (k : Fin t.conns.length) :
    ∀ p ∈ numD X i t k, ∃ (a : X.aIdx) (l r : ℕ), l ≤ QLWin.dl t ∧ r ≤ QLWin.dr t ∧
      p.2 = zeta X i a l r := by
  intro p hp
  cases t with
  | base => exact k.elim0
  | oneL l a =>
      obtain ⟨k, hk⟩ := k
      have : k = 0 := by simpa [ShellIx.conns] using hk
      subst this
      simp only [numD, numDs, dPair, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨a, l + 1, 0, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
      · exact ⟨a, l, 0, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
  | oneR r a =>
      obtain ⟨k, hk⟩ := k
      have : k = 0 := by simpa [ShellIx.conns] using hk
      subst this
      simp only [numD, numDs, dPair, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨a, 0, r + 1, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
      · exact ⟨a, 0, r, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
  | mixD l r a =>
      obtain ⟨k, hk⟩ := k
      have : k = 0 := by simpa [ShellIx.conns] using hk
      subst this
      simp only [numD, numDs, dQuad, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨a, l + 1, r + 1, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
      · exact ⟨a, l + 1, r, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
      · exact ⟨a, l, r + 1, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
      · exact ⟨a, l, r, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
  | mixBC l r a b =>
      obtain ⟨k, hk⟩ := k
      have hk2 : k = 0 ∨ k = 1 := by
        have : k < 2 := by simpa [ShellIx.conns] using hk
        omega
      rcases hk2 with rfl | rfl
      · simp only [numD, numDs, dPair, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨a, l, r + 1, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
        · exact ⟨a, l, r, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
      · simp only [numD, numDs, dPair, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨b, l + 1, r + 1, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
        · exact ⟨b, l, r + 1, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
  | mixBE l r a b =>
      obtain ⟨k, hk⟩ := k
      have hk2 : k = 0 ∨ k = 1 := by
        have : k < 2 := by simpa [ShellIx.conns] using hk
        omega
      rcases hk2 with rfl | rfl
      · simp only [numD, numDs, dPair, List.getD_cons_zero, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨a, l, r + 1, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
        · exact ⟨a, l, r, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
      · simp only [numD, numDs, dPair, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨b, l + 1, r, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩
        · exact ⟨b, l, r, by simp [QLWin.dl], by simp [QLWin.dr], rfl⟩

/-- **The numerators of a shell cost at most `4 · 2^n`** (`Σ|s| ≤ 2` for a difference, `4` for the
mixed one; the mixed shell has one numerator, the double shells two differences). -/
theorem numCost_prod (t : ShellIx X.aIdx) :
    ∏ k : Fin t.conns.length, numCost (numD X i t k) ≤ 4 * 2 ^ t.conns.length := by
  cases t with
  | base =>
      show ∏ k : Fin 0, numCost (numD X i .base k) ≤ 4 * 2 ^ 0
      rw [Fin.prod_univ_zero]
      norm_num
  | oneL l a =>
      show ∏ k : Fin 1, numCost (numD X i (.oneL l a) k) ≤ 4 * 2 ^ 1
      rw [Fin.prod_univ_one]
      norm_num [numCost, numD, numDs, dPair]
  | oneR r a =>
      show ∏ k : Fin 1, numCost (numD X i (.oneR r a) k) ≤ 4 * 2 ^ 1
      rw [Fin.prod_univ_one]
      norm_num [numCost, numD, numDs, dPair]
  | mixD l r a =>
      show ∏ k : Fin 1, numCost (numD X i (.mixD l r a) k) ≤ 4 * 2 ^ 1
      rw [Fin.prod_univ_one]
      norm_num [numCost, numD, numDs, dQuad]
  | mixBC l r a b =>
      show ∏ k : Fin 2, numCost (numD X i (.mixBC l r a b) k) ≤ 4 * 2 ^ 2
      rw [Fin.prod_univ_two]
      norm_num [numCost, numD, numDs, dPair]
  | mixBE l r a b =>
      show ∏ k : Fin 2, numCost (numD X i (.mixBE l r a b) k) ≤ 4 * 2 ^ 2
      rw [Fin.prod_univ_two]
      norm_num [numCost, numD, numDs, dPair]

end ShellTag

section KzLe

/-- **The divided-difference factor is at most `K` times the rows** (the scalar bounds `DDb`, as
in `QPBXW3.core`, but for `kz` alone). -/
theorem kz_le {L : ℕ} (P : Params) (Y : GState L) (j : ℕ) (i : Y.st.ord.idx) (K : ℝ)
    (hK : QPBXW3.DDb P.χ K) (plusAt : ℕ → Config L) (hplus : plusAt j = Y.st.plus) (val : KRow → ℝ)
    (hval : ∀ (l r : ℕ) (u v : Config L),
      val ⟨j, QPBXT.ivOf (QLWin.winS Y.st.part (Y.st.ord.entry i).book l r),
        dset u Y.st.plus (QPBXT.ivOf (QLWin.winS Y.st.part (Y.st.ord.entry i).book l r)),
        dset v Y.st.plus (QPBXT.ivOf (QLWin.winS Y.st.part (Y.st.ord.entry i).book l r))⟩ =
      (Weak.frame Y.st i).gap l r (Transfer.enc Y.st.part u) (Transfer.enc Y.st.part v))
    (hwin : 0 < Weak.win P Y.st i) (t : ShellIx Y.st.aIdx) (u v : Config L) :
    |kz P Y.st i t u v| ≤
      K * ((mtrans val (krows (sinfo P j Y i t) plusAt u v)).map
          fun h => rowF (Weak.win P Y.st i) (val h)).prod := by
  obtain ⟨hK0, hKd⟩ := hK
  obtain ⟨Hf, H1, H2⟩ := hKd _ hwin val
  have hv : ∀ l r, (Weak.frame Y.st i).gap l r (Transfer.enc Y.st.part u)
      (Transfer.enc Y.st.part v) = val ⟨j, QPBXT.ivOf (QLWin.winS Y.st.part (Y.st.ord.entry i).book l r),
        dset u Y.st.plus (QPBXT.ivOf (QLWin.winS Y.st.part (Y.st.ord.entry i).book l r)),
        dset v Y.st.plus (QPBXT.ivOf (QLWin.winS Y.st.part (Y.st.ord.entry i).book l r))⟩ :=
    fun l r => (hval l r u v).symm
  cases t with
  | base =>
      simp only [kz, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv]
      exact Hf _
  | oneL l a =>
      simp only [kz, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv]
      exact H1 _ _
  | oneR r a =>
      simp only [kz, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv]
      exact H1 _ _
  | mixD l r a =>
      simp only [kz, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv]
      exact H1 _ _
  | mixBC l r a b =>
      simp only [kz, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv]
      exact H2 _ _ _
  | mixBE l r a b =>
      simp only [kz, krows, sinfo, depths, List.map_cons, List.map_nil, hplus, hv]
      exact H2 _ _ _

end KzLe

/-! ## The explicit kernel constant -/

/-- The explicit divided-difference constant of the witness cutoff (the one of `QPBXYKerK.kerK`):
`178 · C0`. -/
def Kd : ℝ := 2 * (|QPBXYKerK.C0| + |8 * QPBXYKerK.C0| + |QPBXYKerK.C0| +
  |8 * (8 * QPBXYKerK.C0) + 5 * QPBXYKerK.C0| + |QPBXYKerK.C0 + 8 * QPBXYKerK.C0| +
  |QPBXYKerK.C0|)

theorem Kd_eq : Kd = 4962723660 := by
  norm_num [Kd, QPBXYKerK.C0, abs_of_nonneg]

/-- `Kd` serves the scalar bounds of the witness cutoff. -/
theorem ddKd : QPBXW3.DDb Birth.Stage.Cutoff.witness Kd := by
  have hC : (2 : ℝ) ≤ QPBXYKerK.C0 := by norm_num [QPBXYKerK.C0]
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := QPBXYKerK.fW_bounds Birth.Stage.Cutoff.witness QPBXYKerK.C0 hC
    QPBXYKerK.decayW
  exact QPBXYKerK.dd_explicit Birth.Stage.Cutoff.witness QPBXYKerK.C0 (8 * QPBXYKerK.C0)
    QPBXYKerK.C0 (8 * (8 * QPBXYKerK.C0) + 5 * QPBXYKerK.C0) (QPBXYKerK.C0 + 8 * QPBXYKerK.C0)
    QPBXYKerK.C0 (fun δ x h => by simpa using b0 δ x h) (fun δ x y h => by simpa using b1 δ x y h)
    (fun δ y h => b2 δ y h) (fun δ x y z h => b3 δ x y z h) (fun δ y z h => b4 δ y z h)
    (fun δ z h => b5 δ z h)

/-- **The constant of STRUCT**: `4 · Kd = 2·4·178·C0` (the factor `4` absorbs the numerators:
`Π_k cost_k ≤ 4 · 2^n`). -/
def Kst : ℝ := 19850894640

theorem Kst_eq : Kst = 4 * Kd := by rw [Kd_eq]; norm_num [Kst]

theorem Kst_nonneg : 0 ≤ Kst := by norm_num [Kst]

/-! ## The shell tag at a run state -/

section AtRun
variable (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)

/-- The data of a shell formed at a run state `j'`. -/
def RunSh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop :=
  fun σ κ0 n nums => ∃ (j' : ℕ) (i : (St F γ ω L j').ord.idx) (t : ShellIx (St F γ ω L j').aIdx),
    σ = sinfo (F.Pr γ ω) j' (F.runAt γ ω L j').1 i t ∧
    κ0 = kz (F.Pr γ ω) (St F γ ω L j') i t ∧
    ∃ h : n = t.conns.length, ∀ k, nums k = numD (St F γ ω L j') i t (Fin.cast h k)

/-- **A shell formed at a run state satisfies `ShKer` with `4 Kd`** (windows positive, atoms
supported on their bookings at every clock). -/
theorem runSh_shker (hKd : QPBXW3.DDb (F.Pr γ ω).χ Kd)
    (hwin : ∀ (j' : ℕ) (i : (St F γ ω L j').ord.idx), 0 < Weak.win (F.Pr γ ω) (St F γ ω L j') i)
    (hsupp : ∀ (j' : ℕ) (a : (St F γ ω L j').aIdx),
      MFI.SupportedOn ((St F γ ω L j').part.phys ((St F γ ω L j').atom a).book)
        ((St F γ ω L j').atom a).op)
    (σ : SInfo L) (κ0 : Config L → Config L → ℝ) (n : ℕ) (nums : Fin n → NumD L)
    (h : RunSh F γ ω L σ κ0 n nums) :
    ShKer (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (4 * Kd) σ κ0 n nums := by
  obtain ⟨j', i, t, rfl, rfl, hn, hnums⟩ := h
  subst hn
  have hnums' : nums = numD (St F γ ω L j') i t := funext fun k => hnums k
  subst hnums'
  have hrow : ∀ (l r : ℕ) (u v : Config L), QPT2RL.actRow F γ L ω
      ⟨j', QPBXT.ivOf (QLWin.winS (F.runAt γ ω L j').1.st.part
          (((F.runAt γ ω L j').1.st.ord.entry i).book) l r),
        dset u (F.runAt γ ω L j').1.st.plus (QPBXT.ivOf (QLWin.winS (F.runAt γ ω L j').1.st.part
          ((F.runAt γ ω L j').1.st.ord.entry i).book l r)),
        dset v (F.runAt γ ω L j').1.st.plus (QPBXT.ivOf (QLWin.winS (F.runAt γ ω L j').1.st.part
          ((F.runAt γ ω L j').1.st.ord.entry i).book l r))⟩ =
      (Weak.frame (F.runAt γ ω L j').1.st i).gap l r
        (Transfer.enc (F.runAt γ ω L j').1.st.part u)
        (Transfer.enc (F.runAt γ ω L j').1.st.part v) := by
    intro l r u v
    have := QPBXKer.hGapRow L (F.runAt γ ω L j').1.st
      ((F.runAt γ ω L j').1.st.ord.entry i).book (hsupp j') l r u v
    unfold QPT2RL.actRow
    simp only
    rw [QPBXW3.lab_dset_win, QPBXW3.lab_dset_win]
    exact this.symm
  refine ⟨?_, ?_, ?_⟩
  · intro z z'
    have h1 := kz_le (F.Pr γ ω) (F.runAt γ ω L j').1 j' i Kd hKd (plusRun F γ ω L) rfl
      (QPT2RL.actRow F γ L ω) hrow (hwin j' i) t z z'
    have h2 := numCost_prod (St F γ ω L j') i t
    have h3 : 0 ≤ Rw (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (sinfo (F.Pr γ ω) j' (F.runAt γ ω L j').1 i t) z z' :=
      Rw_nonneg _ _ _ _ _
    have h4 : 0 ≤ ∏ k : Fin t.conns.length, numCost (numD (St F γ ω L j') i t k) :=
      Finset.prod_nonneg fun k _ => numCost_nonneg _
    have hKd0 := hKd.1
    calc |kz (F.Pr γ ω) (St F γ ω L j') i t z z'| *
          ∏ k : Fin t.conns.length, numCost (numD (St F γ ω L j') i t k)
        ≤ (Kd * Rw (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
            (sinfo (F.Pr γ ω) j' (F.runAt γ ω L j').1 i t) z z') *
          (4 * 2 ^ t.conns.length) :=
          mul_le_mul h1 h2 h4 (mul_nonneg hKd0 h3)
      _ = 4 * Kd * 2 ^ t.conns.length * Rw (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
            (sinfo (F.Pr γ ω) j' (F.runAt γ ω L j').1 i t) z z' := by ring
  · intro z z' u v hu hv
    exact kz_const (St F γ ω L j') i (F.Pr γ ω) t u v z z'
      (fun s hs => ⟨hu s hs, hv s hs⟩)
  · intro k p hp z u hu
    obtain ⟨a, l, r, hl, hr, hpa⟩ := numD_spec (St F γ ω L j') i t k p hp
    rw [hpa]
    exact zeta_const (St F γ ω L j') i a l r z u
      (fun s hs => (hu s (QPBXR1.winS_mono _ _ hl hr hs)).symm)

end AtRun

/-! ## 4. Run tags -/

section RT
variable (Sh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop)

/-- Every (non-opaque) shell of a connector-exposing expression satisfies `Sh`. -/
def RT : CEx L → Prop
  | .tex _ => True
  | .leaf _ _ => True
  | .pinch e => RT e
  | .offd e => RT e
  | .res _ e n sh _ => RT e ∧ ∀ k : Fin n, RT (sh k)
  | .conj _ e => RT e
  | .word _ s m sh => RT s ∧ ∀ k : Fin m, RT (sh k)
  | .shell σ _ κ0 p n nums cs => Sh σ κ0 n nums ∧ RT p ∧ ∀ k : Fin n, RT (cs k)
  | .note _ e => RT e

theorem ns_pinch : ∀ σ c κ n cs, (UKind.pinch : UKind L) ≠ .shell σ c κ n cs :=
  fun _ _ _ _ _ h => by cases h

theorem ns_offd : ∀ σ c κ n cs, (UKind.offd : UKind L) ≠ .shell σ c κ n cs :=
  fun _ _ _ _ _ h => by cases h

theorem ns_conj (T : Op L) : ∀ σ c κ n cs, (UKind.conj T : UKind L) ≠ .shell σ c κ n cs :=
  fun _ _ _ _ _ h => by cases h

theorem ns_note (m : QPBXM.Note L) : ∀ σ c κ n cs, (UKind.note m : UKind L) ≠ .shell σ c κ n cs :=
  fun _ _ _ _ _ h => by cases h

/-- **The labelings of a tagged expression under the canonical plan are tagged.** -/
theorem labelingsC_clt (cut : QPBXM.Note L → Bool) :
    ∀ e : CEx L, RT Sh e → ∀ a ∈ labelingsC (stdPlanC cut) e, CLT Sh a
  | .tex e, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .leaf k X, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .res lg e n sh D, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .pinch e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨ns_pinch, labelingsC_clt cut e h b hb⟩
  | .offd e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨ns_offd, labelingsC_clt cut e h b hb⟩
  | .conj T e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨ns_conj T, labelingsC_clt cut e h b hb⟩
  | .note m e, h, a, ha => by
      by_cases hc : (stdPlanC cut).cut m = true
      · simp only [labelingsC, hc, ite_true, List.mem_singleton] at ha; subst ha; trivial
      · simp only [labelingsC, hc, Bool.false_eq_true, ite_false, List.mem_flatMap,
          List.mem_map] at ha
        obtain ⟨w, -, b, hb, rfl⟩ := ha
        exact ⟨ns_note m, labelingsC_clt cut e h b hb⟩
  | .word c s m sh, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨labelingsC_clt cut s h.1 a0 ha0, fun k => ?_⟩
      have hk := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      show CLT Sh (f k).2
      rw [← hfk]
      exact labelingsC_clt cut (sh k) (h.2 k) b hb
  | .shell σ c κ0 p n nums cs, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨⟨rfl, h.1⟩, labelingsC_clt cut p h.2.1 a0 ha0, fun k => ?_⟩
      have hk := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      show CLT Sh (f k).2
      rw [← hfk]
      exact labelingsC_clt cut (cs k) (h.2.2 k) b hb

end RT

section RTRun
variable (Sh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop)

/-- The tag predicate for every index of a ledger. -/
structure RTP {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, RT Sh (e.ord i)
  pend : ∀ q, RT Sh (e.pend q)
  atom : ∀ a, RT Sh (e.atom a)

section PassRT
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y} {Sh}

/-- Shells formed at the pass satisfy `Sh`. -/
def FormsSh (P : Params) (j : ℕ) (Y : GState L) (Sh : SInfo L → (Config L → Config L → ℝ) →
    (n : ℕ) → (Fin n → NumD L) → Prop) : Prop :=
  ∀ (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx),
    Sh (sinfo P j Y i t) (kz P Y.st i t) t.conns.length (numD Y.st i t)

variable (hF : FormsSh P j Y Sh) (he : RTP Sh e)
include hF he

theorem rt_cshExC (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    RT Sh (cshExC P j e c i t) :=
  ⟨hF i t, he.ord i, fun _ => he.atom _⟩

theorem rt_cshEx (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : RT Sh (cshEx P j e i t) :=
  rt_cshExC P j hF he _ i t

theorem rt_cshellEx (x : Weak.AccIx P Y.st) : RT Sh (cshellEx P j e x) :=
  rt_cshEx P j hF he _ _

theorem rt_cresEx (i : Y.st.ord.idx) : RT Sh (cresEx P j e i) :=
  ⟨he.ord i, fun _ => rt_cshEx P j hF he _ _⟩

theorem rt_cseedEx (s : Weak.Seed P Y.st) : RT Sh (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact he.ord i
  · exact he.ord i
  · exact he.ord i
  · exact rt_cresEx P j hF he i
  · exact he.ord i

theorem rt_cwordEx (w : Weak.Word P Y.st) : RT Sh (cwordEx P j e w) :=
  ⟨rt_cseedEx P j hF he _, fun _ => rt_cshellEx P j hF he _⟩

theorem RTP.pass : RTP Sh (e.pass P j) where
  ord := by
    intro x
    show RT Sh (cexPassOrd P j e x)
    rcases x with i | w
    · exact he.ord _
    · exact rt_cwordEx P j hF he _
  pend := by
    intro x
    show RT Sh (cexPassPend P j e x)
    rcases x with ((q | i | w | w) | z)
    · exact he.pend q
    · exact rt_cresEx P j hF he _
    · exact rt_cwordEx P j hF he _
    · exact ⟨he.pend _, fun _ => rt_cshellEx P j hF he _⟩
    · exact ⟨rt_cresEx P j hF he _, fun _ => rt_cshellEx P j hF he _⟩
  atom := by
    intro x
    show RT Sh (cexPassAtom P e x)
    rcases x with a | i
    · exact he.atom _
    · exact he.ord _

end PassRT

theorem RTP.step {Z : GState L} {e : CExP Z} (g : GData Z) (he : RTP Sh e) : RTP Sh (e.step g) where
  ord := by
    intro x
    show RT Sh (cexStepOrd e g x)
    rcases x with i | q
    · exact he.ord _
    · exact he.pend _
  pend := fun q => he.pend _
  atom := by
    intro x
    show RT Sh (cexStepAtom e g x)
    rcases x with a | τ
    · exact he.atom _
    · trivial

end RTRun

section RunTransport
variable (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)

/-- **Every shell of the connector-exposing run is a run-state shell.** -/
theorem rt_texCAt : ∀ j : ℕ, RTP (RunSh F γ ω L) (texCAt F γ ω L j)
  | 0 => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | j + 1 =>
      RTP.step (RunSh F γ ω L) _ (RTP.pass (F.Pr γ ω) j
        (fun i t => ⟨j, i, t, rfl, rfl, rfl, fun _ => rfl⟩) (rt_texCAt j))

/-- **Every labeled term of the root under the canonical plan is tagged.** -/
theorem clt_root (cut : QPBXM.Note L → Bool) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) :
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t), CLT (RunSh F γ ω L) τ :=
  labelingsC_clt _ cut _
    ⟨⟨j, i, t, rfl, rfl, rfl, fun _ => rfl⟩, (rt_texCAt F γ ω L j).ord i, fun _ => trivial⟩

end RunTransport

/-! ## 5. STRUCT at `F3` -/

/-- **STRUCT at Y's rule over `CLEx` at `F3`**, with the explicit constant `Kst = 4 · 178 · C0`
(`C0 = 27880470`, `Kst = 19850894640`). -/
theorem struct_rule (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (hγ : (QXFinal3.F3 P q).InRange γ) (Y : YRuleC (QXFinal3.F3 P q) γ) :
    StructStmtC Y Kst := by
  intro L ω j i t hcf τ hτ
  have hω : AJGood.UnitBox ω := hcf.1
  have hτ' : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t))
      (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) := (List.mem_filter.mp hτ).1
  have hclt := clt_root (QXFinal3.F3 P q) γ ω L _ j i t τ hτ'
  have hKd : QPBXW3.DDb ((QXFinal3.F3 P q).Pr γ ω).χ Kd := ddKd
  have := struct_main (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω)
    (4 * Kd) (RunSh (QXFinal3.F3 P q) γ ω L)
    (fun σ κ0 n nums h => runSh_shker (QXFinal3.F3 P q) γ ω L hKd
      (fun j' g => (QUWt.window_F3 hγ ω L j' g).1)
      (fun j' a => (QUWt.leafMaj_F3 hγ hω L j').2.2.2.2.2 a) σ κ0 n nums h) τ hclt
  rw [Kst_eq]
  exact this

/-- **STRUCT at Y's rule `YRuleF3C`.** -/
theorem struct_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (hγ : (QXFinal3.F3 P q).InRange γ) : StructStmtC (YRuleF3C P q γ) Kst :=
  struct_rule P q γ hγ _

/-- **STRUCT at the corrected rule `YRuleF3CG`.** -/
theorem struct_F3G (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (hγ : (QXFinal3.F3 P q).InRange γ) : StructStmtC (QPBXTCStop.YRuleF3CG P q γ) Kst :=
  struct_rule P q γ hγ _

end QPBXTCStruct

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCStruct
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPBXTC CLEx

theorem struct_ruleg (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (Y : YRuleC (QXFinal3.F3g Crec P q) γ) :
    StructStmtC Y Kst := by
  intro L ω j i t hcf τ hτ
  have hω : AJGood.UnitBox ω := hcf.1
  have hτ' : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t))
      (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t) := (List.mem_filter.mp hτ).1
  have hclt := clt_root (QXFinal3.F3g Crec P q) γ ω L _ j i t τ hτ'
  have hKd : QPBXW3.DDb ((QXFinal3.F3g Crec P q).Pr γ ω).χ Kd := ddKd
  have := struct_main (plusRun (QXFinal3.F3g Crec P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω)
    (4 * Kd) (RunSh (QXFinal3.F3g Crec P q) γ ω L)
    (fun σ κ0 n nums h => runSh_shker (QXFinal3.F3g Crec P q) γ ω L hKd
      (fun j' g => (QUWt.window_F3g hγ ω L j' g).1)
      (fun j' a => (QUWt.leafMaj_F3g hγ hω L j').2.2.2.2.2 a) σ κ0 n nums h) τ hclt
  rw [Kst_eq]
  exact this

end QPBXTCStruct
