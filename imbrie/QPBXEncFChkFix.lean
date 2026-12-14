import imbrie.QPBXEncFChk
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncFRun
import imbrie.QPBXEncF
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm

/-! # QPBXEncFChkFix · the repaired encoder inequality (frozen) and its reduction

Round of 2026-12-08, truth check of L1 (`QPBXEncF.EncMassStmt`); log `QP_ENCFCHK_log.md`.

`QPBXEncFChk.encMass_fails_term_side` shows that L1 is false on the term side: a non-fresh,
non-terminal shell whose window is NOT inside the window of its nearest exposed ancestor pays
nothing for its labels (escape). The paper analysis of the log (§4) adds the `conj`-port risk R1:
a `conj` port is one hull per run of `ndS T`, and both the hull gap between sibling windows in one
run and the `T*`-side change of the parent's window outside the child's window are not paid by
`liveMassF` (which pays `|σ.S ∩ born|`).

**The repair (frozen here, not proved):**
* `escMassF`: a non-fresh, non-terminal shell whose window is not contained in the window of its
  nearest exposed ancestor shell pays its whole window (escape mass);
* `liveMassR`: a live shell pays, per clock `t` of its life, the WHOLE runs of the new cells of
  clock `t` that meet its window (`runsMeet`), instead of `|σ.S ∩ born|`
  (`liveMassF_le_liveMassR`: this pays at least as much);
* `EncMassRStmt`: L1 with `liveMassR` and `escMassF` added; `LiveMassRStmt`, `EscMassFStmt`: the
  new L2 pieces.

**Proved here:** `liveMassF_le_liveMassR`, `liveMassR_empty`, the repaired inequality on the
escape family with `Ce = 1`, `Cb = 0` (`encMassR_escape`; there `labF = |xs|` exactly), and the
reduction `labRunF_of_splitR` (LAB-RUN-F from the repaired split, `Kw = Ce (Kt + Kl + Ke + Ks) +
Cb Ko`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPBXT

namespace QPBXEncFChk

open QPBXEncF QPBXTC CLEx

/-! ## 1. The repaired mass functionals -/

section Fun
variable {L : ℕ}

/-- **ESC-MASS**: a non-fresh, non-terminal exposed shell whose window is not inside the window `W`
of its nearest exposed ancestor shell pays its whole window. (Fresh and terminal shells pay their
whole window in `termMassF` already.) The root is called with `W = ∅` and `fr = true`. -/
def escMassF (cut : Note L → Bool) : Finset (Fin L) → Bool → CEx L → ℕ
  | _, _, .tex _ => 0
  | _, _, .leaf _ _ => 0
  | _, _, .res _ _ _ _ _ => 0
  | W, fr, .pinch e => escMassF cut W fr e
  | W, fr, .offd e => escMassF cut W fr e
  | W, fr, .conj _ e => escMassF cut W fr e
  | W, fr, .note m e => if cut m then 0 else escMassF cut W fr e
  | W, fr, .word _ s m sh => escMassF cut W fr s + ∑ k : Fin m, escMassF cut W fr (sh k)
  | W, fr, .shell σ _ _ p n _ cs =>
      (if fr || decide (QPBXTCSel.nSh cut p = 0) || decide (σ.S ⊆ W) then 0 else σ.S.card) +
        escMassF cut σ.S false p + ∑ k : Fin n, escMassF cut σ.S true (cs k)

/-- **The whole runs of `N` meeting `S`**: the sites of `N` lying in a maximal interval of `N`
that contains a site of `S`. -/
def runsMeet (N S : Finset (Fin L)) : Finset (Fin L) :=
  N.filter fun x => ∃ y ∈ S ∩ N, sameRun (img N) ((x.val : ℕ) : ℤ) ((y.val : ℕ) : ℤ)

theorem inter_sub_runsMeet (N S : Finset (Fin L)) : S ∩ N ⊆ runsMeet N S := by
  intro x hx
  refine Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hx).2, x, hx, fun w h1 h2 => ?_⟩
  simp only [min_self, max_self] at h1 h2
  have : w = ((x.val : ℕ) : ℤ) := le_antisymm h2 h1
  subst this
  simp [img]
  exact ⟨x, (Finset.mem_inter.1 hx).2, rfl⟩

/-- **LIVE-MASS-R** (the R1 repair): a live shell (neither fresh nor terminal) pays, for every clock
`t` of its life `[σ.clock, b)`, the whole runs of the new cells `N t` that meet its window. -/
def liveMassR (cut : Note L → Bool) (N : ℕ → Finset (Fin L)) : Bool → ℕ → CEx L → ℕ
  | _, _, .tex _ => 0
  | _, _, .leaf _ _ => 0
  | _, _, .res _ _ _ _ _ => 0
  | fr, b, .pinch e => liveMassR cut N fr b e
  | fr, b, .offd e => liveMassR cut N fr b e
  | fr, b, .conj _ e => liveMassR cut N fr b e
  | fr, b, .note m e => if cut m then 0 else liveMassR cut N fr b e
  | fr, b, .word _ s m sh => liveMassR cut N fr b s + ∑ k : Fin m, liveMassR cut N fr b (sh k)
  | fr, b, .shell σ _ _ p n _ cs =>
      (if fr || decide (QPBXTCSel.nSh cut p = 0) then 0
        else ∑ t ∈ Finset.Ico σ.clock b, (runsMeet (N t) σ.S).card) +
        liveMassR cut N false σ.clock p + ∑ k : Fin n, liveMassR cut N true σ.clock (cs k)

/-- The born sites of `[lo, hi)` as the union of per-clock new cells. -/
def bornOf (N : ℕ → Finset (Fin L)) (lo hi : ℕ) : Finset (Fin L) := (Finset.Ico lo hi).biUnion N

theorem born_eq_bornOf (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    born F γ ω L = bornOf (newCells F γ ω L) := rfl

/-- One shell: `|S ∩ ⋃ N t| ≤ Σ_t |runsMeet (N t) S|`. -/
theorem card_inter_bornOf_le (N : ℕ → Finset (Fin L)) (S : Finset (Fin L)) (lo hi : ℕ) :
    (S ∩ bornOf N lo hi).card ≤ ∑ t ∈ Finset.Ico lo hi, (runsMeet (N t) S).card := by
  unfold bornOf
  rw [Finset.inter_biUnion]
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun t _ => ?_)
  exact Finset.card_le_card (inter_sub_runsMeet (N t) S)

/-- **The repair pays at least as much as `liveMassF`.** -/
theorem liveMassF_le_liveMassR (cut : Note L → Bool) (N : ℕ → Finset (Fin L)) :
    ∀ (fr : Bool) (b : ℕ) (e : CEx L), liveMassF cut (bornOf N) fr b e ≤ liveMassR cut N fr b e
  | _, _, .tex _ => le_rfl
  | _, _, .leaf _ _ => le_rfl
  | _, _, .res _ _ _ _ _ => le_rfl
  | fr, b, .pinch e => liveMassF_le_liveMassR cut N fr b e
  | fr, b, .offd e => liveMassF_le_liveMassR cut N fr b e
  | fr, b, .conj _ e => liveMassF_le_liveMassR cut N fr b e
  | fr, b, .note m e => by
      simp only [liveMassF, liveMassR]
      split_ifs
      · exact le_rfl
      · exact liveMassF_le_liveMassR cut N fr b e
  | fr, b, .word _ s m sh => by
      simp only [liveMassF, liveMassR]
      exact Nat.add_le_add (liveMassF_le_liveMassR cut N fr b s)
        (Finset.sum_le_sum fun k _ => liveMassF_le_liveMassR cut N fr b (sh k))
  | fr, b, .shell σ _ _ p n _ cs => by
      simp only [liveMassF, liveMassR]
      refine Nat.add_le_add (Nat.add_le_add ?_ (liveMassF_le_liveMassR cut N false σ.clock p))
        (Finset.sum_le_sum fun k _ => liveMassF_le_liveMassR cut N true σ.clock (cs k))
      split_ifs
      · exact le_rfl
      · exact card_inter_bornOf_le N σ.S σ.clock b

/-- With no new cells the repaired live mass is `0`. -/
theorem liveMassR_empty (cut : Note L → Bool) :
    ∀ (fr : Bool) (b : ℕ) (e : CEx L), liveMassR cut (fun _ => ∅) fr b e = 0
  | _, _, .tex _ => rfl
  | _, _, .leaf _ _ => rfl
  | _, _, .res _ _ _ _ _ => rfl
  | fr, b, .pinch e => by simp [liveMassR, liveMassR_empty cut fr b e]
  | fr, b, .offd e => by simp [liveMassR, liveMassR_empty cut fr b e]
  | fr, b, .conj _ e => by simp [liveMassR, liveMassR_empty cut fr b e]
  | fr, b, .note m e => by simp [liveMassR, liveMassR_empty cut fr b e]
  | fr, b, .word _ s m sh => by
      simp [liveMassR, liveMassR_empty cut fr b s, fun k => liveMassR_empty cut fr b (sh k)]
  | fr, b, .shell σ _ _ p n _ cs => by
      simp [liveMassR, liveMassR_empty cut false σ.clock p, runsMeet,
        fun k => liveMassR_empty cut true σ.clock (cs k)]

/-! ## 2. The repair on the escape family -/

theorem term_esc_escE (cut : Note L → Bool) (X : Op L) :
    ∀ (xs : List (Fin L)) (W : Finset (Fin L)), xs.Nodup → (∀ y ∈ xs, ¬ ({y} ⊆ W)) →
      termMassF cut false (escE X xs) + escMassF cut W false (escE X xs) = xs.length
  | [], _, _, _ => rfl
  | y :: ys, W, hnd, hW => by
      have hy : y ∉ ys := (List.nodup_cons.1 hnd).1
      have ih := term_esc_escE cut X ys {y} (List.nodup_cons.1 hnd).2 fun z hz h => hy (by
        have := Finset.singleton_subset_iff.1 h
        rw [Finset.mem_singleton.1 this] at hz
        exact hz)
      have hyW := hW y List.mem_cons_self
      simp only [escE, termMassF, escMassF, σE, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Bool.false_or, Finset.card_singleton, List.length_cons]
      by_cases h0 : QPBXTCSel.nSh cut (escE X ys) = 0 <;> simp [h0, hyW] <;> omega

/-- **The repaired inequality holds on the escape family, with `Ce = 1`, `Cb = 0`**: `labF` (which
is `|xs|`, `labF_escT_le`) is at most `termMassF + liveMassR + escMassF`. -/
theorem encMassR_escape (plusAt : ℕ → Config L) (p : Config L) (hp : ∀ t, plusAt t = p)
    (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ) (X : Op L) (cut : Note L → Bool)
    (b : ℕ) (xs : List (Fin L)) (hnd : xs.Nodup) :
    labF plusAt val keep q (toL (escT p X xs)) ≤
      termMassF cut true (escE X xs) + liveMassR cut (fun _ => ∅) true b (escE X xs) +
        escMassF cut ∅ true (escE X xs) := by
  refine (labF_escT_le plusAt p hp val keep q X xs hnd).trans ?_
  rw [liveMassR_empty]
  cases xs with
  | nil => simp
  | cons x xs =>
      have h := term_esc_escE cut X xs {x} (List.nodup_cons.1 hnd).2 fun z hz h => (List.nodup_cons.1
        hnd).1 (by
          have := Finset.singleton_subset_iff.1 h
          rw [Finset.mem_singleton.1 this] at hz
          exact hz)
      simp only [escE, termMassF, escMassF, σE, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Bool.true_or, ite_true, Finset.card_singleton, List.length_cons]
      omega

end Fun

/-! ## 3. The repaired statements (frozen) and the reduction -/

section Frozen
variable {F : RuleFam} {γ : ℝ}

/-- **L1, repaired** (open): `labF ≤ Ce · (termMassF + liveMassR + escMassF + seedF) +
Cb · (facF + 1)` at every capped shell. Differs from `QPBXEncF.EncMassStmt` by `liveMassR` in place
of `liveMassF` (whole runs of new cells, R1) and the added escape mass. -/
def EncMassRStmt (Y : YRuleC F γ) (Ce Cb : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t,
        (labF (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) ≤
          Ce * ((termMassF (Y.cut L ω j i t) true (texShellAtC F γ ω L j i t) : ℝ) +
            (liveMassR (Y.cut L ω j i t) (newCells F γ ω L) true (j + 1)
              (texShellAtC F γ ω L j i t) : ℝ) +
            (escMassF (Y.cut L ω j i t) ∅ true (texShellAtC F γ ω L j i t) : ℝ) +
            (seedF (usubF (toL τ)) (toL τ) : ℝ)) +
          Cb * ((facF (toL τ) : ℝ) + 1)

/-- **L2, LIVE-MASS-R** (open): the whole-run live mass is linear. -/
def LiveMassRStmt (Y : YRuleC F γ) (Kl : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      (liveMassR (Y.cut L ω j i t) (newCells F γ ω L) true (j + 1) (texShellAtC F γ ω L j i t) : ℝ) ≤
        Kl * grade F γ ω L j i

/-- **L2, ESC-MASS** (open; it is `0` if exposed windows nest, which is not proved anywhere). -/
def EscMassFStmt (Y : YRuleC F γ) (Ke : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      (escMassF (Y.cut L ω j i t) ∅ true (texShellAtC F γ ω L j i t) : ℝ) ≤ Ke * grade F γ ω L j i

/-- **LAB-RUN-F from the repaired split** (as `QPBXEncF.labRunF_of_split`). -/
theorem labRunF_of_splitR {Y : YRuleC F γ} {Ce Cb Kt Kl Ke Ks Ko Kw : ℝ} (hCe : 0 ≤ Ce)
    (hCb : 0 ≤ Cb) (hE : EncMassRStmt Y Ce Cb) (hT : TermMassFStmt Y Kt) (hL : LiveMassRStmt Y Kl)
    (hX : EscMassFStmt Y Ke) (hS : SeedMassFStmt Y Ks) (hO : OpsRunStmtC Y Ko)
    (hKw : Ce * (Kt + Kl + Ke + Ks) + Cb * Ko ≤ Kw) : LabRunStmtF Y Kw := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h1 := hE L ω j i t hf τ hτ
  have h2 := hT L ω j i t hf
  have h3 := hL L ω j i t hf
  have h3' := hX L ω j i t hf
  have h4 := hS L ω j i t hf τ hτ
  have h5 := hO L ω j i t hf τ hτ
  have hfo := facF_le_opsB (toL τ)
  have hfo' : (facF (toL τ) : ℝ) + 1 ≤ ((4 + QPBXFlow.opsB (toL τ) : ℕ) : ℝ) := by
    push_cast
    have : (16 * facF (toL τ) : ℝ) ≤ QPBXFlow.opsB (toL τ) := by exact_mod_cast hfo
    have : (0 : ℝ) ≤ facF (toL τ) := Nat.cast_nonneg _
    linarith
  have hm : (termMassF (Y.cut L ω j i t) true (texShellAtC F γ ω L j i t) : ℝ) +
      (liveMassR (Y.cut L ω j i t) (newCells F γ ω L) true (j + 1) (texShellAtC F γ ω L j i t) : ℝ) +
      (escMassF (Y.cut L ω j i t) ∅ true (texShellAtC F γ ω L j i t) : ℝ) +
      (seedF (usubF (toL τ)) (toL τ) : ℝ) ≤ (Kt + Kl + Ke + Ks) * grade F γ ω L j i := by
    linarith
  have hc : (facF (toL τ) : ℝ) + 1 ≤ Ko * grade F γ ω L j i := le_trans hfo' h5
  calc _ ≤ _ := h1
    _ ≤ Ce * ((Kt + Kl + Ke + Ks) * grade F γ ω L j i) + Cb * (Ko * grade F γ ω L j i) := by
        gcongr
    _ = (Ce * (Kt + Kl + Ke + Ks) + Cb * Ko) * grade F γ ω L j i := by ring
    _ ≤ Kw * grade F γ ω L j i := mul_le_mul_of_nonneg_right hKw hn

end Frozen

end QPBXEncFChk
