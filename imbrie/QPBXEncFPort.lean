import imbrie.QPBXEncFOps
import imbrie.QPBXRunOps
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun

/-! # QPBXEncFPort · PORT-RUN for the charge-flow encoder: term side, reduction, obstruction

Round of 2026-12-08, package **PORT-RUN** (`BX_workorder11_enccf.md` §8); log `QP_ENCFPORT_log.md`.
No existing file is edited.

`portF U τ` (`QPBXEncFRun`) counts, per pass, one port per opaque leaf, `3 m + 1` per word (header
markers, two reading-point jumps per colleague, the seed's spine node) and, per `conj T` node,
`2 · #runs of ndS T meeting U ∩ ndS T` (`conjPorts`), with `U = usubF τ` the tracked sites of the
**whole** term.

* **§1 term side (proved).** `cpF U τ`: the `conj` part of `portF`.
  - `portF_le_cpF`: `4 · portF U τ ≤ opsB τ + 4 + 4 · cpF U τ` (leaves and word ports are paid by
    OPS at `1/4` per op: leaves `= 1 + #colleagues`, and `opsB` pays `16` per colleague, `12` per
    word).
  - `portF_le_runs`: if every `conj` node meets at most `r ≥ 2` runs (`RunsLe U r τ`), then
    `6 · portF U τ ≤ r · opsB τ + 6` (`opsB` pays `12` per `conj` node).
  - `cpF_le_sites`: `cpF U τ ≤ 2 · Σ_conj |U ∩ ndS T|` (`card_grp_le_card`).
* **§2 the reduction (proved).** `portRun_of_cp`: OPS-RUN at `Ko` and the frozen `ConjSumStmt Y Kc`
  give `PortRunStmt Y Kp` for every `Kp ≥ Ko/4 + Kc`. `portRun_of_runs`: OPS-RUN at `Ko` and the
  frozen `ConjRunStmt Y r` (`r ≥ 2`) give it for every `Kp ≥ r Ko / 6`. At `YRuleF3CO`, from
  TREE-LINK's two open inputs (`opsRun_F3O_K`, `Ko = 151`): `portRun_F3O_of_cp` (`Kp ≥ 151/4 + Kc`,
  so `Kp = 193` needs `Kc ≤ 155.25`), `portRun_F3O_of_runs` (`r ≤ 7`, every `Kp ≥ 1057/6 ≈ 176.2`,
  in particular `193`).
* **§3 the obstruction (proved, term side).** `cexP m` (on `2 m` sites): a word with `m`
  colleagues, colleague `k` a `conj Tpar` node over an opaque leaf with the labelled site `2k`;
  `Tpar` changes exactly the even sites (`ndS_Tpar`). Then `U` = the `m` even sites, every `conj`
  node meets `m` runs, `portF ≥ 2 m²` (`portF_cexP_ge`) while `opsB = 12 + 28 m` (`opsB_cexP`)
  and `|U| ≤ m` (`card_usubF_cexP_le`). Headline `cexP_unbounded`: no bound
  `portF ≤ C · (4 + opsB + |U|)` holds. So PORT-RUN does **not** follow from OPS-RUN and the
  tracked mass; it needs the run-side input `ConjSumStmt`, which is quadratic-prone
  (multiplicity of `conj Tall_t` nodes at one clock × runs of `newCells t` in the global `U`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cover QPBXT
open QPBXTC CLEx QPBXEncF

namespace QPBXEncFPort

/-! ## 1. Term side -/

section Term
variable {L : ℕ}

/-- **The `conj` part of `portF`**. -/
def cpF (U : Finset ℤ) : LEx L → ℕ
  | .opq _ => 0
  | .un k _ _ _ a => conjPorts U k + cpF U a
  | .word _ _ _ _ a0 _ _ _ _ as => cpF U a0 + ∑ k, cpF U (as k)

/-- **Every `conj` node meets at most `r` runs** (`conjPorts ≤ 2 r`). -/
def RunsLe (U : Finset ℤ) (r : ℕ) : LEx L → Prop
  | .opq _ => True
  | .un k _ _ _ a => conjPorts U k ≤ 2 * r ∧ RunsLe U r a
  | .word _ _ _ _ a0 _ _ _ _ as => RunsLe U r a0 ∧ ∀ k, RunsLe U r (as k)

/-- The charged tracked sites a `conj` node can change. -/
def conjSites (U : Finset ℤ) : UKind L → ℕ
  | .conj T => (U ∩ ndS T).card
  | _ => 0

/-- **`Σ_conj |U ∩ ndS T|`**. -/
def cjS (U : Finset ℤ) : LEx L → ℕ
  | .opq _ => 0
  | .un k _ _ _ a => conjSites U k + cjS U a
  | .word _ _ _ _ a0 _ _ _ _ as => cjS U a0 + ∑ k, cjS U (as k)

/-- At most one group per charged site. -/
theorem card_grp_le_card (A ch : Finset ℤ) : (grp A ch).card ≤ ch.card := by
  rw [grp]; exact Finset.card_image_le

theorem conjPorts_le (U : Finset ℤ) : ∀ k : UKind L, conjPorts U k ≤ 2 * conjSites U k
  | .conj T => by
      simp only [conjPorts, conjSites]
      exact Nat.mul_le_mul_left 2 (card_grp_le_card _ _)
  | .pinch => le_refl _
  | .offd => le_refl _
  | .note _ => le_refl _
  | .shell _ _ _ _ _ => le_refl _

/-- **`cpF ≤ 2 · Σ_conj |U ∩ ndS T|`**. -/
theorem cpF_le_sites (U : Finset ℤ) : ∀ τ : LEx L, cpF U τ ≤ 2 * cjS U τ
  | .opq _ => by simp [cpF, cjS]
  | .un k _ _ _ a => by
      have h1 := conjPorts_le U k
      have h2 := cpF_le_sites U a
      simp only [cpF, cjS]
      omega
  | .word _ _ _ _ a0 m _ _ _ as => by
      have h0 := cpF_le_sites U a0
      have hk : ∑ k : Fin m, cpF U (as k) ≤ ∑ k : Fin m, 2 * cjS U (as k) :=
        Finset.sum_le_sum fun k _ => cpF_le_sites U (as k)
      simp only [cpF, cjS]
      rw [Nat.mul_add, Finset.mul_sum]
      omega

/-- **The leaves and the word ports are paid by OPS**: `4 · portF ≤ opsB + 4 + 4 · cpF`. -/
theorem portF_le_cpF (U : Finset ℤ) :
    ∀ τ : LEx L, 4 * portF U τ ≤ QPBXFlow.opsB τ + 4 + 4 * cpF U τ
  | .opq _ => by simp [portF, cpF, QPBXFlow.opsB]
  | .un k _ _ _ a => by
      have := portF_le_cpF U a
      simp only [portF, cpF, QPBXFlow.opsB]
      omega
  | .word _ _ _ _ a0 m _ _ _ as => by
      have h0 := portF_le_cpF U a0
      have hk : ∑ k : Fin m, 4 * portF U (as k) ≤
          ∑ k : Fin m, (QPBXFlow.opsB (as k) + 4 + 4 * cpF U (as k)) :=
        Finset.sum_le_sum fun k _ => portF_le_cpF U (as k)
      simp only [portF, cpF, QPBXFlow.opsB]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hk
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega

theorem runsLe_mono (U : Finset ℤ) {r r' : ℕ} (h : r ≤ r') :
    ∀ τ : LEx L, RunsLe U r τ → RunsLe U r' τ
  | .opq _, _ => trivial
  | .un _ _ _ _ a, hx => ⟨le_trans hx.1 (Nat.mul_le_mul_left 2 h), runsLe_mono U h a hx.2⟩
  | .word _ _ _ _ a0 _ _ _ _ as, hx =>
      ⟨runsLe_mono U h a0 hx.1, fun k => runsLe_mono U h (as k) (hx.2 k)⟩

/-- **With at most `r ≥ 2` runs per `conj` node**: `6 · portF ≤ r · opsB + 6`. -/
theorem portF_le_runs (U : Finset ℤ) {r : ℕ} (hr : 2 ≤ r) :
    ∀ τ : LEx L, RunsLe U r τ → 6 * portF U τ ≤ r * QPBXFlow.opsB τ + 6
  | .opq _, _ => by simp [portF, QPBXFlow.opsB]
  | .un k _ _ _ a, h => by
      have h1 := portF_le_runs U hr a h.2
      have h2 := h.1
      simp only [portF, QPBXFlow.opsB]
      have : r * (12 + QPBXFlow.rowsMax k + QPBXFlow.opsB a) =
          12 * r + r * QPBXFlow.rowsMax k + r * QPBXFlow.opsB a := by ring
      rw [this]
      omega
  | .word _ _ _ _ a0 m _ _ _ as, h => by
      have h0 := portF_le_runs U hr a0 h.1
      have hk : ∑ k : Fin m, 6 * portF U (as k) ≤ ∑ k : Fin m, (r * QPBXFlow.opsB (as k) + 6) :=
        Finset.sum_le_sum fun k _ => portF_le_runs U hr (as k) (h.2 k)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum] at hk
      simp only [portF, QPBXFlow.opsB]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have e : r * (12 + QPBXFlow.opsB a0 + (m * 16 + ∑ k : Fin m, QPBXFlow.opsB (as k))) =
          12 * r + r * QPBXFlow.opsB a0 + 16 * (r * m) + r * ∑ k : Fin m, QPBXFlow.opsB (as k) := by
        ring
      rw [e]
      have hrm : 2 * m ≤ r * m := Nat.mul_le_mul_right m hr
      omega

end Term

/-! ## 2. The run side: frozen inputs and the reduction -/

section Run
variable {F : RuleFam} {γ : ℝ}

/-- **CONJ-SUM** (run side, open; frozen): the `conj` ports of every surviving term are `≤ K_c n`.
Believed **false** for every constant (see `cexP_unbounded` and the log): unverified on the run. -/
def ConjSumStmt (Y : YRuleC F γ) (Kc : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t,
        (cpF (usubF (toL τ)) (toL τ) : ℝ) ≤ Kc * grade F γ ω L j i

/-- **CONJ-RUNS** (run side, open; frozen): in every surviving term every `conj T` node meets at
most `r` runs of `ndS T` on the tracked sites. Believed **false** (unverified on the run). -/
def ConjRunStmt (Y : YRuleC F γ) (r : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t, RunsLe (usubF (toL τ)) r (toL τ)

/-- **PORT-RUN from OPS-RUN and CONJ-SUM**: every `Kp ≥ Ko/4 + Kc`. -/
theorem portRun_of_cp {Y : YRuleC F γ} {Ko Kc Kp : ℝ} (hO : OpsRunStmtC Y Ko)
    (hC : ConjSumStmt Y Kc) (hK : Ko / 4 + Kc ≤ Kp) : PortRunStmt Y Kp := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h1 := portF_le_cpF (usubF (toL τ)) (toL τ)
  have h1' : (4 * portF (usubF (toL τ)) (toL τ) : ℝ) ≤
      ((4 + QPBXFlow.opsB (toL τ) : ℕ) : ℝ) + 4 * (cpF (usubF (toL τ)) (toL τ) : ℝ) := by
    push_cast; exact_mod_cast (by omega : 4 * portF (usubF (toL τ)) (toL τ) ≤
      4 + QPBXFlow.opsB (toL τ) + 4 * cpF (usubF (toL τ)) (toL τ))
  have h2 := hO L ω j i t hf τ hτ
  have h3 := hC L ω j i t hf τ hτ
  have h4 : (Ko / 4 + Kc) * grade F γ ω L j i ≤ Kp * grade F γ ω L j i :=
    mul_le_mul_of_nonneg_right hK hn
  push_cast at h1' h2
  nlinarith

/-- **PORT-RUN from OPS-RUN and CONJ-RUNS** (`r ≥ 2`): every `Kp ≥ r Ko / 6`. -/
theorem portRun_of_runs {Y : YRuleC F γ} {Ko Kp : ℝ} {r : ℕ} (hr : 2 ≤ r) (hO : OpsRunStmtC Y Ko)
    (hR : ConjRunStmt Y r) (hK : r * Ko / 6 ≤ Kp) : PortRunStmt Y Kp := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h1 := portF_le_runs (usubF (toL τ)) hr (toL τ) (hR L ω j i t hf τ hτ)
  have h1' : (6 * portF (usubF (toL τ)) (toL τ) : ℝ) ≤
      (r : ℝ) * ((4 + QPBXFlow.opsB (toL τ) : ℕ) : ℝ) := by
    have : 6 * portF (usubF (toL τ)) (toL τ) ≤ r * (4 + QPBXFlow.opsB (toL τ)) := by
      have : r * (4 + QPBXFlow.opsB (toL τ)) = 4 * r + r * QPBXFlow.opsB (toL τ) := by ring
      omega
    exact_mod_cast this
  have h2 := hO L ω j i t hf τ hτ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h3 : (r : ℝ) * ((4 + QPBXFlow.opsB (toL τ) : ℕ) : ℝ) ≤ r * (Ko * grade F γ ω L j i) :=
    mul_le_mul_of_nonneg_left h2 hr0
  have h4 : r * Ko / 6 * grade F γ ω L j i ≤ Kp * grade F γ ω L j i :=
    mul_le_mul_of_nonneg_right hK hn
  have : (portF (usubF (toL τ)) (toL τ) : ℝ) ≤ r * Ko / 6 * grade F γ ω L j i := by
    have := le_trans h1' h3
    nlinarith
  exact le_trans this h4

end Run

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **PORT-RUN at `YRuleF3CO` from CONJ-SUM** (and TREE-LINK's two open inputs, through
`opsRun_F3O_K` at `Ko = 151`): every `Kp ≥ 151/4 + Kc`. At `Kp = 193`: `Kc ≤ 155.25`. -/
theorem portRun_F3O_of_cp (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3)) {Kc Kp : ℝ}
    (hCS : ConjSumStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Kc) (hK : 151 / 4 + Kc ≤ Kp) :
    PortRunStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Kp :=
  portRun_of_cp (QPBXRun.opsRun_F3O_K γ hγ hS hC le_rfl) hCS hK

/-- **PORT-RUN at `YRuleF3CO` from CONJ-RUNS with `r ≤ 7`**: every `Kp ≥ 1057/6 ≈ 176.2`, in
particular `Kp = 193`. (`r = 8` would give `604/3 ≈ 201.3 > 193`.) -/
theorem portRun_F3O_of_runs (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3)) {r : ℕ} (hr : r ≤ 7)
    (hR : ConjRunStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) r) {Kp : ℝ}
    (hK : 1057 / 6 ≤ Kp) :
    PortRunStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Kp := by
  -- a bound at `r` is a bound at `max r 2`
  have hR' : ConjRunStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) (max r 2) := by
    unfold ConjRunStmt at hR ⊢
    intro L ω j i t hf τ hτ
    exact runsLe_mono _ (le_max_left r 2) _ (hR L ω j i t hf τ hτ)
  refine portRun_of_runs (le_max_right r 2) (QPBXRun.opsRun_F3O_K γ hγ hS hC le_rfl) hR' ?_
  have : ((max r 2 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast max_le hr (by norm_num)
  linarith

end F3

/-! ## 3. The obstruction: `conj` ports are not paid by OPS and the tracked mass -/

section Cex

/-- `x`, `y` in one run of `A` gives `x` in `A` when `x = y`. -/
theorem sameRun_self {A : Finset ℤ} {x : ℤ} (hx : x ∈ A) : sameRun A x x := by
  intro w h1 h2
  rw [min_self] at h1
  rw [max_self] at h2
  rwa [le_antisymm h2 h1]

/-- **Separated charged sites give one group each.** -/
theorem card_grp_of_sep (A ch : Finset ℤ) (hA : ch ⊆ A)
    (hs : ∀ x ∈ ch, ∀ y ∈ ch, sameRun A x y → x = y) : (grp A ch).card = ch.card := by
  rw [grp]
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  simp only at hxy
  have hy' : y ∈ ch.filter fun y' => sameRun A x y' := by
    rw [hxy]
    exact Finset.mem_filter.2 ⟨hy, sameRun_self (hA hy)⟩
  exact hs x hx y hy (Finset.mem_filter.1 hy').2

/-- **An operator changing exactly the even sites**: the identity on odd sites, anything on even
sites. -/
def Tpar (L : ℕ) : Op L :=
  Matrix.of fun u v => if ∀ s : Fin L, s.val % 2 = 1 → u s = v s then 1 else 0

/-- The even sites. -/
def evS (L : ℕ) : Finset (Fin L) := Finset.univ.filter fun s => s.val % 2 = 0

theorem ndS_Tpar (L : ℕ) : ndS (Tpar L) = img (evS L) := by
  rw [ndS, evS]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, v, h1, h2⟩
    have hc : ∀ t : Fin L, t.val % 2 = 1 → u t = v t := by
      by_contra hc
      exact h1 (by simp only [Tpar, Matrix.of_apply, hc, ↓reduceIte])
    by_contra hs
    exact h2 (hc s (by omega))
  · intro hs
    have hc : ∀ t : Fin L, t.val % 2 = 1 → Function.update (0 : Config L) s 1 t = (0 : Config L) t := by
      intro t ht
      have hts : t ≠ s := by
        rintro rfl
        omega
      rw [Function.update_of_ne hts]
    refine ⟨Function.update 0 s 1, 0, ?_, ?_⟩
    · have e : Tpar L (Function.update 0 s 1) 0 = 1 := by
        unfold Tpar
        rw [Matrix.of_apply]
        exact ite_eq_left_of_eq_true _ _ (eq_true hc)
      rw [e]
      exact one_ne_zero
    · rw [Function.update_self, Pi.zero_apply]
      decide

/-- **The family**: on `2 m` sites, a word whose `m` colleagues are `conj Tpar` nodes over an
opaque leaf, colleague `k` labelled on the site `2 k`. -/
def cexP (m : ℕ) : LEx (2 * m) :=
  .word 1 ∅ 0 0 (.opq (.leaf .start 0)) m (fun k => {⟨2 * k.val, by omega⟩}) (fun _ => 0)
    (fun _ => 0) (fun _ => .un (.conj (Tpar (2 * m))) ∅ 0 0 (.opq (.leaf .start 0)))

/-- The labelled sites `2 k`. -/
def evZ (m : ℕ) : Finset ℤ := Finset.univ.image fun k : Fin m => (2 * (k.val : ℤ))

theorem card_evZ (m : ℕ) : (evZ m).card = m := by
  have hi : Function.Injective fun k : Fin m => (2 * (k.val : ℤ)) := by
    intro a b h
    have h' : 2 * (a.val : ℤ) = 2 * b.val := h
    exact Fin.ext (by omega)
  rw [evZ, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

theorem mem_imgP {L : ℕ} {S : Finset (Fin L)} {x : ℤ} :
    x ∈ img S ↔ ∃ s ∈ S, ((s : ℕ) : ℤ) = x := by
  simp [img]

theorem usubF_cexP (m : ℕ) : usubF (cexP m) = evZ m := by
  ext x
  have e1 : usubF (cexP m) = img ∅ ∪ usubF (LEx.opq (.leaf .start 0) : LEx (2 * m)) ∪
      (Finset.univ : Finset (Fin m)).biUnion fun k =>
        img {(⟨2 * k.val, by omega⟩ : Fin (2 * m))} ∪
          usubF (LEx.un (.conj (Tpar (2 * m))) ∅ 0 0 (.opq (.leaf .start 0))) := rfl
  rw [e1]
  simp only [usubF, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_imgP,
    Finset.notMem_empty, false_and, exists_false, Finset.mem_singleton, exists_eq_left, or_false,
    false_or, evZ, Finset.mem_image]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

theorem card_usubF_cexP_le (m : ℕ) : (usubF (cexP m)).card ≤ m := by
  rw [usubF_cexP, card_evZ]

theorem evZ_sub_ndS (m : ℕ) : evZ m ⊆ ndS (Tpar (2 * m)) := by
  rw [ndS_Tpar]
  intro x hx
  simp only [evZ, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨k, rfl⟩ := hx
  rw [mem_imgP]
  refine ⟨⟨2 * k.val, by omega⟩, ?_, by push_cast; ring⟩
  simp [evS]

/-- **Every `conj` node of the family meets `m` runs.** -/
theorem card_grp_cexP (m : ℕ) :
    m ≤ (grp (ndS (Tpar (2 * m))) (usubF (cexP m) ∩ ndS (Tpar (2 * m)))).card := by
  have hsub : evZ m ⊆ usubF (cexP m) ∩ ndS (Tpar (2 * m)) := by
    rw [usubF_cexP]
    exact Finset.subset_inter (subset_refl _) (evZ_sub_ndS m)
  refine le_trans (le_of_eq ?_) (QPBXEncFOps.card_grp_le _ _ _ hsub)
  rw [card_grp_of_sep _ _ (evZ_sub_ndS m), card_evZ]
  intro x hx y hy hxy
  simp only [evZ, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  by_contra hne
  have hw := hxy (min (2 * (a.val : ℤ)) (2 * (b.val : ℤ)) + 1)
    (by omega) (by omega)
  rw [ndS_Tpar, mem_imgP] at hw
  obtain ⟨s, hs, hsv⟩ := hw
  simp only [evS, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hab : (a.val : ℤ) ≠ b.val := fun h => hne (by rw [h])
  omega

/-- **`portF ≥ 2 m²`** on the family. -/
theorem portF_cexP_ge (m : ℕ) : 2 * m * m ≤ portF (usubF (cexP m)) (cexP m) := by
  have hc := card_grp_cexP m
  have e : portF (usubF (cexP m)) (cexP m) = 3 * m + 1 + 1 + m *
      (2 * (grp (ndS (Tpar (2 * m))) (usubF (cexP m) ∩ ndS (Tpar (2 * m)))).card + 1) := by
    conv_lhs => rw [cexP]
    simp only [portF, conjPorts, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  rw [e]
  have := Nat.mul_le_mul_left m (by omega : 2 * m ≤
    2 * (grp (ndS (Tpar (2 * m))) (usubF (cexP m) ∩ ndS (Tpar (2 * m)))).card + 1)
  nlinarith

/-- **`opsB = 12 + 28 m`** on the family. -/
theorem opsB_cexP (m : ℕ) : QPBXFlow.opsB (cexP m) = 12 + 28 * m := by
  simp only [cexP, QPBXFlow.opsB, QPBXFlow.rowsMax, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- **The obstruction** (term side): no bound `portF ≤ C · (4 + opsB + |U|)`. Hence PORT-RUN does
not follow from OPS-RUN and any linear bound on the tracked sites; the `conj` ports need their own
run-side input (`ConjSumStmt`). -/
theorem cexP_unbounded (C : ℕ) : ∃ m : ℕ,
    C * (4 + QPBXFlow.opsB (cexP m) + (usubF (cexP m)).card) < portF (usubF (cexP m)) (cexP m) := by
  refine ⟨23 * C + 1, ?_⟩
  have h1 := portF_cexP_ge (23 * C + 1)
  have h2 := card_usubF_cexP_le (23 * C + 1)
  rw [opsB_cexP]
  have h3 := Nat.mul_le_mul_left C h2
  nlinarith

end Cex

end QPBXEncFPort
