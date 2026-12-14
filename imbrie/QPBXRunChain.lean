import imbrie.QPBXTCSel
import imbrie.QPBXFlowOps
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC

/-! # QPBXRunChain · wrapper chains of the connector-exposing run (packages C10 OPS-RUN, C11 BITS-RUN)

Round QA (2026-12-08), packages **C10 OPS-RUN**, **C11 BITS-RUN**; log `QP_RUN_log.md`.

The only part of `opsB` that is not paid by a node of the root's actual tree is the **wrapper
chain** of a carried record: one `note` per pass, a `note` and a `conj` per step. This file bounds
every chain by the clock of the word that consumes it, along the run, with no hypothesis.

* `opsE cut e`: the operation count of the canonical labelings of `e` (all labelings of `e` have
  the same shadow cost): **`opsB_toL_labelingsC`** `opsB (toL τ) = opsE cut e`.
* `CC b a s w e` (**chain control** at clock `b`): every maximal chain of wrappers (`note`, `conj`)
  of the exposed region, counted from the last structural node (`a` wrappers already used), has at
  most `3 b` wrappers; a creation note `note m (word …)` restarts the count at the clock `m.k` of the
  word; a `pinch`/`offd` is never directly (through wrappers) below another `pinch`/`offd`
  (`s = false`); a bare word occurs only directly below its creation note (`w = true`); every shell
  has at most three windows.
* **`ccs_run`**: along every run from a start of clock `≥ 1`, every ordinary and pending record
  satisfies `CC k 2 false false` and every atom `CC k 2 true false`, `k` the state's clock
  (chains `≤ 3k − 2`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXM QPBXT QPBXTC

namespace QPBXRun

open CLEx

variable {L : ℕ}

/-! ## 1. The operation count of the labelings of an expression -/

/-- **The operation count of the canonical labelings of `e`** under the cut `cut` (the shadow cost
`opsB ∘ toL`, the same for every labeling). -/
def opsE (cut : Note L → Bool) : CEx L → ℕ
  | .tex _ => 0
  | .leaf _ _ => 0
  | .res .. => 0
  | .pinch e => 12 + opsE cut e
  | .offd e => 12 + opsE cut e
  | .conj _ e => 12 + opsE cut e
  | .note m e => if cut m then 0 else 12 + opsE cut e
  | .word _ s m sh => 12 + opsE cut s + ∑ k : Fin m, (16 + opsE cut (sh k))
  | .shell σ _ _ p n _ cs => 24 + σ.wins.length + opsE cut p + ∑ k : Fin n, (16 + opsE cut (cs k))

/-- **Every canonical labeling of `e` has shadow operation count `opsE cut e`.** -/
theorem opsB_toL_labelingsC (cut : Note L → Bool) :
    ∀ e : CEx L, ∀ τ ∈ labelingsC (stdPlanC cut) e, QPBXFlow.opsB (toL τ) = opsE cut e
  | .tex e, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; rfl
  | .leaf k X, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; rfl
  | .res lg e n sh D, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; rfl
  | .pinch e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      simp [toL, QPBXFlow.opsB, QPBXFlow.rowsMax, opsE, opsB_toL_labelingsC cut e b hb]
  | .offd e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      simp [toL, QPBXFlow.opsB, QPBXFlow.rowsMax, opsE, opsB_toL_labelingsC cut e b hb]
  | .conj T e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      simp [toL, QPBXFlow.opsB, QPBXFlow.rowsMax, opsE, opsB_toL_labelingsC cut e b hb]
  | .note m e, a, ha => by
      by_cases hc : cut m = true
      · simp only [labelingsC, stdPlanC, hc, ite_true, List.mem_singleton] at ha
        subst ha
        simp [toL, QPBXFlow.opsB, opsE, hc]
      · simp only [labelingsC, stdPlanC, hc, Bool.false_eq_true, ite_false, List.mem_flatMap,
          List.mem_map] at ha
        obtain ⟨w, -, b, hb, rfl⟩ := ha
        simp [toL, QPBXFlow.opsB, QPBXFlow.rowsMax, opsE, hc, opsB_toL_labelingsC cut e b hb]
  | .word c s m sh, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      have hk : ∀ k, QPBXFlow.opsB (toL (f k).2) = opsE cut (sh k) := by
        intro k
        have hk := QPBXT.mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact opsB_toL_labelingsC cut (sh k) b hb
      simp only [toL, QPBXFlow.opsB, opsE, opsB_toL_labelingsC cut s a0 ha0, hk]
  | .shell σ c κ0 p n nums cs, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      have hk : ∀ k, QPBXFlow.opsB (toL (f k).2) = opsE cut (cs k) := by
        intro k
        have hk := QPBXT.mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact opsB_toL_labelingsC cut (cs k) b hb
      simp only [toL, QPBXFlow.opsB, QPBXFlow.rowsMax, opsE, opsB_toL_labelingsC cut p a0 ha0, hk]
      omega

/-! ## 2. Chain control -/

/-- Whether an expression is a bare word. -/
def isWord : CEx L → Bool
  | .word .. => true
  | _ => false

theorem isWordC_of_isWord {e : CEx L} (h : isWord e = true) : IsWordC e := by
  cases e <;> simp_all [isWord, IsWordC]

/-- **Chain control at clock `b`.** `a`: wrappers already used in the current chain (budget
`3 b`); `s`: a `pinch`/`offd` may follow; `w`: this position is directly below a creation note
(only there a bare word may occur, and only there). -/
def CC : ℕ → ℕ → Bool → Bool → CEx L → Prop
  | b, a, _, w, .tex _ => w = false ∧ a ≤ 3 * b
  | b, a, _, w, .leaf _ _ => w = false ∧ a ≤ 3 * b
  | b, a, _, w, .res .. => w = false ∧ a ≤ 3 * b
  | b, a, s, w, .pinch e => w = false ∧ s = true ∧ a ≤ 3 * b ∧ CC b 0 false false e
  | b, a, s, w, .offd e => w = false ∧ s = true ∧ a ≤ 3 * b ∧ CC b 0 false false e
  | b, a, s, w, .conj _ e => w = false ∧ a + 1 ≤ 3 * b ∧ CC b (a + 1) s false e
  | b, _, _, w, .word _ s _ sh => w = true ∧ CC b 0 true false s ∧ ∀ k, CC b 0 true false (sh k)
  | b, a, _, w, .shell σ _ _ p _ _ cs => w = false ∧ a ≤ 3 * b ∧ σ.wins.length ≤ 3 ∧
      CC b 0 true false p ∧ ∀ k, CC b 0 true false (cs k)
  | b, a, s, w, .note m e => w = false ∧ a + 1 ≤ 3 * b ∧
      (isWord e = true → CC m.k 0 s true e) ∧ (isWord e = false → CC b (a + 1) s false e)

/-- A controlled expression outside a creation note is not a bare word. -/
theorem isWord_of_CC {b a : ℕ} {s : Bool} {e : CEx L} (h : CC b a s false e) : isWord e = false := by
  cases e <;> simp_all [CC, isWord]

/-- **Monotonicity**: a larger clock with at most `3` more wrappers per clock, a laxer split flag. -/
theorem CC.mono : ∀ (e : CEx L) {b b' a a' : ℕ} {s s' w : Bool}, CC b a s w e → b ≤ b' →
    a' + 3 * b ≤ a + 3 * b' → (s = true → s' = true) → CC b' a' s' w e
  | .tex _, _, _, _, _, _, _, _, h, _, hab, _ => ⟨h.1, by have := h.2; omega⟩
  | .leaf _ _, _, _, _, _, _, _, _, h, _, hab, _ => ⟨h.1, by have := h.2; omega⟩
  | .res .., _, _, _, _, _, _, _, h, _, hab, _ => ⟨h.1, by have := h.2; omega⟩
  | .pinch e, _, _, _, _, _, _, _, h, hb, hab, hs =>
      ⟨h.1, hs h.2.1, by have := h.2.2.1; omega, CC.mono e h.2.2.2 hb (by omega) id⟩
  | .offd e, _, _, _, _, _, _, _, h, hb, hab, hs =>
      ⟨h.1, hs h.2.1, by have := h.2.2.1; omega, CC.mono e h.2.2.2 hb (by omega) id⟩
  | .conj _ e, _, _, _, _, _, _, _, h, hb, hab, hs =>
      ⟨h.1, by have := h.2.1; omega, CC.mono e h.2.2 hb (by omega) hs⟩
  | .word _ s _ sh, _, _, _, _, _, _, _, h, hb, _, _ =>
      ⟨h.1, CC.mono s h.2.1 hb (by omega) id, fun k => CC.mono (sh k) (h.2.2 k) hb (by omega) id⟩
  | .shell σ _ _ p _ _ cs, _, _, _, _, _, _, _, h, hb, hab, _ =>
      ⟨h.1, by have := h.2.1; omega, h.2.2.1, CC.mono p h.2.2.2.1 hb (by omega) id,
        fun k => CC.mono (cs k) (h.2.2.2.2 k) hb (by omega) id⟩
  | .note m e, _, _, _, _, _, _, _, h, hb, hab, hs =>
      ⟨h.1, by have := h.2.1; omega,
        fun hw => CC.mono e (h.2.2.1 hw) le_rfl (by omega) hs,
        fun hw => CC.mono e (h.2.2.2 hw) hb (by omega) hs⟩

/-! ## 3. Along the run -/

/-- **Chain control of a ledger** at clock `b` with `a` wrappers used. -/
structure CCS (b a : ℕ) {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, CC b a false false (e.ord i)
  pend : ∀ q, CC b a false false (e.pend q)
  atom : ∀ x, CC b a true false (e.atom x)

theorem ccs_start (Y0 : GState L) (hk : 1 ≤ Y0.st.k) : CCS Y0.st.k 2 (CExP.start Y0) where
  ord _ := ⟨rfl, by omega, (fun h => absurd h (by simp [isWord])), (fun _ => ⟨rfl, by omega⟩)⟩
  pend _ := ⟨rfl, by omega, (fun h => absurd h (by simp [isWord])), (fun _ => ⟨rfl, by omega⟩)⟩
  atom _ := ⟨rfl, by omega, (fun h => absurd h (by simp [isWord])), (fun _ => ⟨rfl, by omega⟩)⟩

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

theorem cc_shell (he : CCS Y.st.k 2 e) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    CC Y.st.k 0 true false (cshEx P j e i t) := by
  refine ⟨rfl, Nat.zero_le _, ?_, ⟨rfl, rfl, Nat.zero_le _, CC.mono _ (he.ord i) le_rfl (by omega)
    (fun h => h)⟩, fun k => CC.mono _ (he.atom _) le_rfl (by omega) (fun h => h)⟩
  show (QPBXT.sinfo P j Y i t).wins.length ≤ 3
  simpa [QPBXT.sinfo] using QPBXTCSel.depths_length_le t

theorem cc_res (i : Y.st.ord.idx) {a : ℕ} {s : Bool} (ha : a ≤ 3 * Y.st.k) :
    CC Y.st.k a s false (cresEx P j e i) :=
  ⟨rfl, ha⟩

theorem cc_seed (he : CCS Y.st.k 2 e) (sd : Weak.Seed P Y.st) :
    CC Y.st.k 0 true false (cseedEx P j e sd) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := sd
  cases κ
  · exact CC.mono _ (he.ord i) le_rfl (by omega) (fun _ => rfl)
  · exact ⟨rfl, rfl, Nat.zero_le _, CC.mono _ (he.ord i) le_rfl (by omega) id⟩
  · exact ⟨rfl, rfl, Nat.zero_le _, CC.mono _ (he.ord i) le_rfl (by omega) id⟩
  · exact cc_res P j i (Nat.zero_le _)
  · exact CC.mono _ (he.ord i) le_rfl (by omega) (fun _ => rfl)

/-- A creation note over a word whose seed and colleagues are controlled at the note's clock. -/
theorem cc_create {b a : ℕ} {s : Bool} (m : Note L) (c : ℝ) (sd : CEx L) (n : ℕ)
    (sh : Fin n → CEx L) (ha : a + 1 ≤ 3 * b) (hs : CC m.k 0 true false sd)
    (hsh : ∀ k, CC m.k 0 true false (sh k)) : CC b a s false (.note m (.word c sd n sh)) :=
  ⟨rfl, ha, (fun _ => ⟨rfl, hs, hsh⟩), (fun h => absurd h (by simp [isWord]))⟩

/-- A note over a non-word. -/
theorem cc_note {b a : ℕ} {s : Bool} (m : Note L) {x : CEx L} (ha : a + 1 ≤ 3 * b)
    (hx : CC b (a + 1) s false x) : CC b a s false (.note m x) :=
  ⟨rfl, ha, (fun h => absurd h (by rw [isWord_of_CC hx]; simp)), (fun _ => hx)⟩

theorem cc_word (he : CCS Y.st.k 2 e) (hk : 1 ≤ Y.st.k) (m : Note L) (hm : m.k = Y.st.k)
    (w : Weak.Word P Y.st) : CC Y.st.k 1 false false (.note m (cwordEx P j e w)) := by
  refine cc_create m _ _ _ _ (by omega) ?_ ?_
  · rw [hm]; exact cc_seed P j he _
  · intro k; rw [hm]; exact cc_shell P j he _ _

/-- **Chain control through the weak pass**: `2 → 1` wrappers used, same clock. -/
theorem ccs_pass (he : CCS Y.st.k 2 e) (hk : 1 ≤ Y.st.k) :
    CCS (gpassZ P Y).st.k 1 (e.pass P j) where
  ord := by
    intro x
    show CC Y.st.k 1 false false (.note _ (cexPassOrd P j e x))
    rcases x with i | w
    · exact cc_note _ (by omega) (he.ord i.1)
    · exact cc_word P j he hk _ rfl w.1
  pend := by
    intro x
    show CC Y.st.k 1 false false (.note _ (cexPassPend P j e x))
    rcases x with ((q | i | w | w) | z)
    · exact cc_note _ (by omega) (he.pend q)
    · exact cc_note _ (by omega) (cc_res P j i.1 (by omega))
    · exact cc_word P j he hk _ rfl w.1
    · refine cc_create _ _ _ _ _ (by omega) ?_ (fun k => ?_)
      · show CC Y.st.k 0 true false _
        exact CC.mono _ (he.pend w.seed) le_rfl (by omega) (fun _ => rfl)
      · show CC Y.st.k 0 true false _
        exact cc_shell P j he _ _
    · refine cc_create _ _ _ _ _ (by omega) ?_ (fun k => ?_)
      · show CC Y.st.k 0 true false (cresEx P j e z.seed)
        exact cc_res P j _ (Nat.zero_le _)
      · show CC Y.st.k 0 true false _
        exact cc_shell P j he _ _
  atom := by
    intro x
    show CC Y.st.k 1 true false (.note _ (cexPassAtom P e x))
    rcases x with a | i
    · exact cc_note _ (by omega) (he.atom a)
    · exact cc_note _ (by omega) ⟨rfl, rfl, by omega, CC.mono _ (he.ord i.1) le_rfl (by omega) id⟩

end Pass

section Step
variable {Z : GState L} (g : GData Z) {e : CExP Z}

/-- **Chain control through a gated step**: `1 → 2` wrappers used, clock `+1`. -/
theorem ccs_step (he : CCS Z.st.k 1 e) (hk : 1 ≤ Z.st.k) : CCS (Z.st.k + 1) 2 (e.step g) where
  ord := by
    intro x
    show CC (Z.st.k + 1) 2 false false (.note _ (cexStepOrd e g x))
    rcases x with i | q
    · exact cc_note _ (by omega) ⟨rfl, by omega, CC.mono _ (he.ord i) (by omega) (by omega) id⟩
    · exact cc_note _ (by omega) ⟨rfl, by omega, CC.mono _ (he.pend q.1) (by omega) (by omega) id⟩
  pend := by
    intro q
    exact cc_note _ (by omega) ⟨rfl, by omega, CC.mono _ (he.pend q.1) (by omega) (by omega) id⟩
  atom := by
    intro x
    show CC (Z.st.k + 1) 2 true false (.note _ (cexStepAtom e g x))
    rcases x with a | τ
    · exact cc_note _ (by omega) (CC.mono _ (he.atom a.1) (by omega) (by omega) id)
    · exact cc_note _ (by omega) ⟨rfl, by omega⟩

end Step

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

/-- **Chain control along the run**: at every state, clock `k`, chains of at most `3k − 2`
wrappers on top of every record and atom, and the inner chains controlled by their words'
clocks. -/
theorem ccs_run (hk : 1 ≤ Y0.st.k) :
    ∀ j, CCS (runStW P par D gate Y0 R0 j).1.st.k 2 (texCW P par D gate Y0 R0 j)
  | 0 => ccs_start Y0 hk
  | j + 1 => by
    have ih := ccs_run hk j
    have hk' : 1 ≤ (runStW P par D gate Y0 R0 j).1.st.k := by
      rw [runStW_clock]; omega
    have hp := ccs_pass P j ih hk'
    exact ccs_step _ hp hk'

end Run

end QPBXRun
