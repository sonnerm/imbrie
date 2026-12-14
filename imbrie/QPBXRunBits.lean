import imbrie.QPBXRunOps
import imbrie.QPT2Cover
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QUBxTree

/-! # QPBXRunBits · BITS-RUN at `10⁵`: the tree half proved, the geometric half frozen (package C11)

Round QA (2026-12-08), package **C11 BITS-RUN**; log `QP_RUNOPS_log.md`.

`bitsB` pays nothing at wrappers (`note`, `conj`, `pinch`, `offd` have empty label sites and no
rows), so the wrapper chains of OPS-RUN are free here; it pays logarithms at shells and at the
sorted colleague anchors of words. Under stage nesting the cost is still linear, by the same
counting device as OPS-RUN (`QPBXRunCount`), with two new features:

* a word's **first gap** is measured from the cursor of its *scope* (the window of the nearest
  enclosing shell, or the root's anchor), so it costs `A + B b` with `b` the scope's clock, and a
  scope contains at most `b` words through seeds (chronology) — whence `b (A + B b)` per scope;
* the **sorted gaps** of a word with `m` colleagues inside a hull `H ≤ C_g M` (`M` the word's mass)
  cost `≤ m (1 + log₂(1 + C_g a′_c)) + M/(a′_c ln 2)` by concavity; the first part is paid per
  colleague, the second (`K M/a′_c`) telescopes along chronology like `Σ 1/a′_ℓ`.

**Proved here.**
* `phiB A B C K g b t`: the BITS budget of a tree at scope clock `b` (per word `A + B b + K M/g c`,
  per colleague `C + B c`); **`phiB_le`**: `phiB b t ≤ b′ (A + B b) + Wb b′ · mass` under chronology
  below `b′`, the floor and the shape, `Wb b′ = Σ_{ℓ<b′} (K + C + Bℓ + 3ℓ(A + Bℓ))/g ℓ`.
* `Wb_F3_le`: at `F3` with `A, B ≤ 1000`, `C ≤ 10⁴`, `K ≤ 100`: `Wb ≤ 3760`; `sq_le_pow`:
  `k² ≤ 4 · 1.7^k`.
* **`bitsRun_of_tree`**: the frozen `BitsTreeStmt` (below) at a rule of `F3` gives
  `BitsRunStmtC Y 100000` (paper constant of the reduction: `≤ 7217 n`).

**Frozen** (`BitsTreeStmt`, the geometric half, with its paper proof in `QP_RUNOPS_log.md` §4): at every
capped shell, every surviving term's bits are at most `D + C + 2B(j+1) + phiB (j+1) rootT` for some
`A, B ≤ 1000`, `C ≤ 10⁴`, `K ≤ 100`, `D ≤ 1000`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPT2Cover QPBXTC QUBxTree

namespace QPBXRun

open AT CLEx

/-! ## 1. The BITS budget of a tree -/

section Budget
variable (A B C K : ℝ) (g : ℕ → ℕ)

/-- **The BITS budget of an actual tree** at the scope clock `b` (the clock of the cursor's
window): per word of clock `c` its first gap `A + B b` and the concave rest `K M/g c`; per colleague
of a word of clock `c` its node bits `C + B c` (its principal and connectors open scopes of clock
`c`). -/
def phiB : ℕ → AT → ℝ
  | _, .leaf .. => 0
  | b, .word c _ _ _ y gs => A + B * b + K * ((y.mass + gs.mass : ℕ) : ℝ) / (g c : ℝ) +
      phiB b y + phiB c gs
  | _, .gnil => 0
  | b, .gcons _ _ _ p cs r => C + B * b + phiB b p + phiB b cs + phiB b r
  | _, .cnil => 0
  | b, .ccons y r => phiB b y + phiB b r
  | b, .split _ y => phiB b y

/-- The per-colleague weight `w(c) = C + B c + 3 c (A + B c)` (node, principal scope, two
connector scopes). -/
def wB (c : ℕ) : ℝ := C + B * c + 3 * c * (A + B * c)

/-- `Wb b = Σ_{ℓ < b} (K + w(ℓ))/g ℓ`. -/
def Wb (b : ℕ) : ℝ := ∑ ℓ ∈ Finset.range b, (K + wB A B C ℓ) / (g ℓ : ℝ)

variable {A B C K g}

theorem Wb_succ (c : ℕ) : Wb A B C K g (c + 1) = Wb A B C K g c + (K + wB A B C c) / (g c : ℝ) := by
  simp [Wb, Finset.sum_range_succ]

theorem Wb_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (b : ℕ) : 0 ≤ Wb A B C K g b :=
  Finset.sum_nonneg fun ℓ _ => by unfold wB; positivity

theorem Wb_mono (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) {a b : ℕ} (h : a ≤ b) :
    Wb A B C K g a ≤ Wb A B C K g b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun ℓ _ _ => by
    unfold wB; positivity

/-- **The BITS budget is linear in the mass**, scopes counted by chronology. -/
theorem phiB_le (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hg : ∀ ℓ, 1 ≤ g ℓ) (t : AT) :
    (∀ b' b c0, Chron b' t → Fl g c0 t → Sh .coef t →
      phiB A B C K g b t ≤ b' * (A + B * b) + Wb A B C K g b' * t.mass) ∧
    (∀ c, Chron c t → Fl g c t → Sh .gens t →
      phiB A B C K g c t ≤ t.top * wB A B C c + Wb A B C K g c * t.mass) ∧
    (∀ k b' c, Chron b' t → Fl g c t → Sh (.conns k) t →
      phiB A B C K g c t ≤ k * (b' * (A + B * c)) + Wb A B C K g b' * t.mass) := by
  induction t with
  | leaf k m c iv =>
    refine ⟨fun b' b _ _ _ _ => ?_, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
    have := Wb_nonneg (g := g) hA hB hC hK b'
    simp only [phiB, AT.mass]
    positivity
  | word c sk iv x y gs ihy ihg =>
    refine ⟨fun b' b c0 hb hf hs => ?_, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
    obtain ⟨hcb, hcy, hcg⟩ := hb
    obtain ⟨hfy, hfg⟩ := hf
    obtain ⟨hsy, hsg, hne⟩ := hs
    have h1 := ihy.1 c b c hcy hfy hsy
    have h2 := ihg.2.1 c hcg hfg hsg
    have h3 := ((QUBxSize.gens_le hg gs).2.1 c hcg hfg hsg).2
    have hgpos : (0 : ℝ) < g c := by exact_mod_cast hg c
    have hT : Wb A B C K g (c + 1) ≤ Wb A B C K g b' := Wb_mono hA hB hC hK hcb
    rw [Wb_succ] at hT
    have hmy : (0 : ℝ) ≤ y.mass := Nat.cast_nonneg _
    have hw0 : 0 ≤ wB A B C c := by unfold wB; positivity
    have hAB : 0 ≤ A + B * b := by positivity
    have hcb' : (c : ℝ) + 1 ≤ b' := by exact_mod_cast hcb
    have hq : (gs.top : ℝ) * wB A B C c ≤ wB A B C c / (g c : ℝ) * gs.mass := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hgpos]
      rw [mul_comm (gs.top : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hw0
    have hKq : K * ((y.mass : ℝ) + gs.mass) / (g c : ℝ) = K / (g c : ℝ) * (y.mass + gs.mass) := by
      rw [div_mul_eq_mul_div]
    have hwq : wB A B C c / (g c : ℝ) * gs.mass ≤ wB A B C c / (g c : ℝ) * (y.mass + gs.mass) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmy) (div_nonneg hw0 hgpos.le)
    simp only [phiB, AT.mass, Nat.cast_add]
    rw [hKq]
    have hM : (0 : ℝ) ≤ y.mass + gs.mass := by positivity
    have hfin : (Wb A B C K g c + (K + wB A B C c) / (g c : ℝ)) * (y.mass + gs.mass) ≤
        Wb A B C K g b' * (y.mass + gs.mass) := mul_le_mul_of_nonneg_right hT hM
    have hchain : ((c : ℝ) + 1) * (A + B * b) ≤ b' * (A + B * b) :=
      mul_le_mul_of_nonneg_right hcb' hAB
    rw [add_div] at hfin
    linarith only [h1, h2, hq.trans hwq, hfin, hchain]
  | gnil =>
    refine ⟨fun _ _ _ _ _ h => h.elim, fun c _ _ _ => ?_, fun _ _ _ _ _ h => h.elim⟩
    simp [phiB, AT.mass, AT.top]
  | gcons d iv x p cs r ihp ihc ihr =>
    refine ⟨fun _ _ _ _ _ h => h.elim, fun c hc hf hs => ?_, fun _ _ _ _ _ h => ?_⟩
    · obtain ⟨hcp, hcc, hcr⟩ := hc
      obtain ⟨-, hfp, hfc, hfr⟩ := hf
      obtain ⟨hsp, hsc, hsr⟩ := hs
      have h1 := ihp.1 c c c hcp hfp hsp
      have h2 := ihc.2.2 2 c c hcc hfc hsc
      have h3 := ihr.2.1 c hcr hfr hsr
      simp only [phiB, AT.mass, AT.top, Nat.cast_add, Nat.cast_one]
      unfold wB at h3 ⊢
      push_cast at h2
      linarith only [h1, h2, h3]
    · cases h
  | cnil =>
    refine ⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun k b' c _ _ _ => ?_⟩
    have hb0 : (0 : ℝ) ≤ b' := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    simp only [phiB, AT.mass, Nat.cast_zero, mul_zero, add_zero]
    positivity
  | ccons y r ihy ihr =>
    refine ⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun k b' c hb hf hs => ?_⟩
    cases k with
    | zero => exact hs.elim
    | succ k =>
      obtain ⟨hby, hbr⟩ := hb
      obtain ⟨hfy, hfr⟩ := hf
      obtain ⟨hsy, hsr⟩ := hs
      have h1 := ihy.1 b' c c hby hfy hsy
      have h2 := ihr.2.2 k b' c hbr hfr hsr
      simp only [phiB, AT.mass, Nat.cast_add, Nat.cast_succ]
      linarith only [h1, h2]
  | split bb y ihy =>
    refine ⟨fun b' b c0 hb hf hs => ?_, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
    simpa [phiB, AT.mass] using ihy.1 b' b c0 hb hf hs

end Budget

/-! ## 2. Constants at `F3` -/

/-- `Σ_{ℓ < b} ℓ² x^ℓ + x^b (b² S₀ + 2 b S₁ + S₂) = S₂` at `x = 10/17`
(`S₀ = 17/7`, `S₁ = 170/49`, `S₂ = 4590/343`). -/
theorem sum_sq_geom (b : ℕ) :
    ∑ ℓ ∈ Finset.range b, (ℓ : ℝ) ^ 2 * (10 / 17 : ℝ) ^ ℓ +
      (10 / 17 : ℝ) ^ b * ((b : ℝ) ^ 2 * (17 / 7) + 2 * b * (170 / 49) + 4590 / 343) =
        4590 / 343 := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast
    linear_combination ih

theorem sum_sq_geom_le (b : ℕ) :
    ∑ ℓ ∈ Finset.range b, (ℓ : ℝ) ^ 2 * (10 / 17 : ℝ) ^ ℓ ≤ 4590 / 343 := by
  have h := sum_sq_geom b
  have : 0 ≤ (10 / 17 : ℝ) ^ b * ((b : ℝ) ^ 2 * (17 / 7) + 2 * b * (170 / 49) + 4590 / 343) := by
    positivity
  linarith

/-- **`Wb ≤ 3760` at `F3`** for `A, B ≤ 1000`, `C ≤ 10⁴`, `K ≤ 100`, uniformly in `b`. -/
theorem Wb_F3_le (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (ω : Disorder) {A B C K : ℝ}
    (hA : 0 ≤ A) (hA' : A ≤ 1000) (hB : 0 ≤ B) (hB' : B ≤ 1000) (hC : 0 ≤ C) (hC' : C ≤ 10000)
    (hK : 0 ≤ K) (hK' : K ≤ 100) (b : ℕ) :
    Wb A B C K ((QXFinal3.F3 P q).Pr γ ω).ashell b ≤ 3760 := by
  unfold Wb
  have hterm : ∀ ℓ ∈ Finset.range b, (K + wB A B C ℓ) /
      ((((QXFinal3.F3 P q).Pr γ ω).ashell ℓ : ℕ) : ℝ) ≤
      20 / (19 * 22) * (10100 * (10 / 17 : ℝ) ^ ℓ + 4000 * ((ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ) +
        3000 * ((ℓ : ℝ) ^ 2 * (10 / 17 : ℝ) ^ ℓ)) := by
    intro ℓ _
    rw [QUWt.F3_ashell]
    have h := QUWt.inv_ashT_le ℓ
    have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    have hn : 0 ≤ K + wB A B C ℓ := by unfold wB; positivity
    have hnum : K + wB A B C ℓ ≤ 10100 + 4000 * ℓ + 3000 * (ℓ : ℝ) ^ 2 := by
      unfold wB
      linarith only [hK', hC', mul_le_mul_of_nonneg_left hB' (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ 2),
        mul_le_mul_of_nonneg_left hA' hl, mul_le_mul_of_nonneg_left hB' hl]
    have hp : (0 : ℝ) ≤ 20 / (19 * 22) * (10 / 17 : ℝ) ^ ℓ := by positivity
    calc (K + wB A B C ℓ) / (QPConstEx.ashT ℓ : ℝ)
        = (K + wB A B C ℓ) * (1 / (QPConstEx.ashT ℓ : ℝ)) := by ring
      _ ≤ (K + wB A B C ℓ) * (20 / (19 * 22) * (10 / 17 : ℝ) ^ ℓ) :=
          mul_le_mul_of_nonneg_left h hn
      _ ≤ (10100 + 4000 * ℓ + 3000 * (ℓ : ℝ) ^ 2) * (20 / (19 * 22) * (10 / 17 : ℝ) ^ ℓ) :=
          mul_le_mul_of_nonneg_right hnum hp
      _ = _ := by ring
  have h0 := sum_geom_le b
  have h1 := sum_mul_geom_le b
  have h2 := sum_sq_geom_le b
  calc ∑ ℓ ∈ Finset.range b, (K + wB A B C ℓ) / ((((QXFinal3.F3 P q).Pr γ ω).ashell ℓ : ℕ) : ℝ)
      ≤ ∑ ℓ ∈ Finset.range b, 20 / (19 * 22) * (10100 * (10 / 17 : ℝ) ^ ℓ +
          4000 * ((ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ) + 3000 * ((ℓ : ℝ) ^ 2 * (10 / 17 : ℝ) ^ ℓ)) :=
        Finset.sum_le_sum hterm
    _ = 20 / (19 * 22) * (10100 * ∑ ℓ ∈ Finset.range b, (10 / 17 : ℝ) ^ ℓ +
          4000 * ∑ ℓ ∈ Finset.range b, (ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ +
          3000 * ∑ ℓ ∈ Finset.range b, (ℓ : ℝ) ^ 2 * (10 / 17 : ℝ) ^ ℓ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 20 / (19 * 22) * (10100 * (17 / 7) + 4000 * (170 / 49) + 3000 * (4590 / 343)) := by
        gcongr
    _ ≤ 3760 := by norm_num

/-- `k² ≤ 4 · 1.7^k`. -/
theorem sq_le_pow : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ 4 * (17 / 10 : ℝ) ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | k + 5 => by
    have ih := sq_le_pow (k + 4)
    push_cast at ih ⊢
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hp : (17 / 10 : ℝ) ^ (k + 5) = (17 / 10 : ℝ) ^ (k + 4) * (17 / 10) := pow_succ _ _
    rw [hp]
    linarith only [ih, hk, sq_nonneg (k : ℝ)]

/-! ## 3. The frozen geometric half and the reduction -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **BITS against the tree (frozen; the geometric half of BITS-RUN).** At every capped shell of
`F3`, the bits of every surviving term of the rule are at most the root's own node bits
`D + C + 2 B (j+1)` plus the BITS budget `phiB (j+1)` of the root's actual tree, for some
`A, B ≤ 1000`, `C ≤ 10⁴`, `K ≤ 100`, `D ≤ 1000`. Paper proof: `QP_RUNOPS_log.md` §4 (per shell
`3 nbits(hull S) + 3 Σ_rows (nbits clock + nbits offset + nbits length)`, all `≤ log₂` of the
principal's window `≤ C_w a_{c+1}`; per word the first gap from the scope's cursor and the sorted
gaps by concavity; wrappers and connector anchors cost `0`). -/
def BitsTreeStmt {γ : ℝ} (Y : YRuleC (QXFinal3.F3 P q) γ) : Prop :=
  ∃ A B C K D : ℝ, 0 ≤ A ∧ A ≤ 1000 ∧ 0 ≤ B ∧ B ≤ 1000 ∧ 0 ≤ C ∧ C ≤ 10000 ∧ 0 ≤ K ∧ K ≤ 100 ∧
    0 ≤ D ∧ D ≤ 1000 ∧
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
        ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
          (QPBXFlow.bitsB (toL τ) (CD.lo (key (QXFinal3.F3 P q) γ ω L j i) + 1) : ℝ) ≤
            D + C + 2 * B * ((j + 1 : ℕ) : ℝ) +
              phiB A B C K ((QXFinal3.F3 P q).Pr γ ω).ashell (j + 1)
                (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i)

/-- **BITS-RUN at `10⁵` from BITS against the tree** (every rule of `F3`). Paper constant of the
reduction: `≤ (3760 + 2000 + 1000 + 182 + 275) n = 7217 n`. -/
theorem bitsRun_of_tree {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) (Y : YRuleC (QXFinal3.F3 P q) γ)
    (h : BitsTreeStmt Y) : BitsRunStmtC Y 100000 := by
  obtain ⟨A, B, C, K, D, hA, hA', hB, hB', hC, hC', hK, hK', hD, hD', hT⟩ := h
  intro L ω j i t hf τ hτ
  have hω : AJGood.UnitBox ω := hf.1
  have h0 := hT L ω j i t hf τ hτ
  have hG := QUBxTreeRun.good_runTrees (QXFinal.legal_X _ hγ) hω L j
  have hg : ∀ ℓ, 1 ≤ ((QXFinal3.F3 P q).Pr γ ω).ashell ℓ := fun ℓ =>
    (SH.withRq_valid (QXFinal3.F3 P q).bp (QXFinal.legal_X _ hγ).valid).one_le_ashell ℓ
  have h1 := (phiB_le hA hB hC hK hg (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i)).1 (j + 1) (j + 1)
    (j + 1) (hG.cord i) (hG.ford i _) (hG.sord i)
  have hm : (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i).mass = grade (QXFinal3.F3 P q) γ ω L j i :=
    hG.mord i
  rw [hm] at h1
  have hW := Wb_F3_le P q γ ω hA hA' hB hB' hC hC' hK hK' (j + 1)
  have hjn : j + 1 ≤ grade (QXFinal3.F3 P q) γ ω L j i := clock_le_grade hγ hω L j i
  have hn40 : (40 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := QUWt.grade_ge_F3 hγ hω L j i
  have hjn' : ((j + 1 : ℕ) : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := by exact_mod_cast hjn
  -- `(j+1)² ≤ 4 · 1.7^{j+1} ≤ (4/22) a_{j+1} ≤ (4/22) n`
  have hsq : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 4 / 22 * grade (QXFinal3.F3 P q) γ ω L j i := by
    have h2 := sq_le_pow (j + 1)
    have h3 := QPConstEx.aT_ge_pow (j + 1)
    have hX := QUWt.wf_runAt (QXFinal.legal_X _ hγ) hω L j
    have hk := (QPT2Cover.run_clock_accepted (QXFinal.legal_X _ hγ) hω L j).1
    have h4 := hX.j4.ord i
    rw [hk] at h4
    have h5 : QPConstEx.aT (j + 1) ≤ grade (QXFinal3.F3 P q) γ ω L j i := h4
    have h5' : (QPConstEx.aT (j + 1) : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := by
      exact_mod_cast h5
    linarith only [h2, h3, h5']
  set n : ℝ := (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) with hn
  set k : ℝ := ((j + 1 : ℕ) : ℝ) with hkdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : k * (A + B * k) ≤ 1000 * n + 1000 * (4 / 22 * n) := by
    have : k * (A + B * k) = A * k + B * k ^ 2 := by ring
    rw [this]
    exact add_le_add (mul_le_mul hA' hjn' hk0 (by norm_num))
      (mul_le_mul hB' hsq (sq_nonneg _) (by norm_num))
  have e2 : 2 * B * k ≤ 2000 * n :=
    mul_le_mul (by linarith only [hB']) hjn' hk0 (by norm_num)
  have e3 : Wb A B C K ((QXFinal3.F3 P q).Pr γ ω).ashell (j + 1) * n ≤ 3760 * n :=
    mul_le_mul_of_nonneg_right hW hn0
  have h1' : phiB A B C K ((QXFinal3.F3 P q).Pr γ ω).ashell (j + 1)
      (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) ≤ k * (A + B * k) +
        Wb A B C K ((QXFinal3.F3 P q).Pr γ ω).ashell (j + 1) * n := h1
  linarith only [h0, h1', e1, e2, e3, hC', hD', hn40]

/-- **BITS-RUN at `YRuleF3CO`, `10⁵`**, from the frozen geometric half. -/
theorem bitsRun_F3O (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (h : BitsTreeStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ)) :
    BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 100000 :=
  bitsRun_of_tree hγ _ h

end F3

end QPBXRun

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXRun
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem Wb_F3_leg (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (ω : Disorder) {A B C K : ℝ}
    (hA : 0 ≤ A) (hA' : A ≤ 1000) (hB : 0 ≤ B) (hB' : B ≤ 1000) (hC : 0 ≤ C) (hC' : C ≤ 10000)
    (hK : 0 ≤ K) (hK' : K ≤ 100) (b : ℕ) :
    Wb A B C K ((QXFinal3.F3g Crec P q).Pr γ ω).ashell b ≤ 3760 := by
  have heq : ((QXFinal3.F3g Crec P q).Pr γ ω).ashell = ((QXFinal3.F3 P q).Pr γ ω).ashell := by
    funext k
    rw [QUWt.F3_ashellg, QUWt.F3_ashell]
  rw [heq]
  exact Wb_F3_le P q γ ω hA hA' hB hB' hC hC' hK hK' b

end QPBXRun
namespace QPBXRun
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open CLEx
variable {P : DisorderLaw} {q : QXFinal3.Par}

def BitsTreeStmtg {γ : ℝ} (Y : YRuleC (QXFinal3.F3g Crec P q) γ) : Prop :=
  ∃ A B C K D : ℝ, 0 ≤ A ∧ A ≤ 1000 ∧ 0 ≤ B ∧ B ≤ 1000 ∧ 0 ≤ C ∧ C ≤ 10000 ∧ 0 ≤ K ∧ K ≤ 100 ∧
    0 ≤ D ∧ D ≤ 1000 ∧
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
        ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
          (QPBXFlow.bitsB (toL τ) (CD.lo (key (QXFinal3.F3g Crec P q) γ ω L j i) + 1) : ℝ) ≤
            D + C + 2 * B * ((j + 1 : ℕ) : ℝ) +
              phiB A B C K ((QXFinal3.F3g Crec P q).Pr γ ω).ashell (j + 1)
                (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i)

end QPBXRun
