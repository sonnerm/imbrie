import imbrie.QLShell
import imbrie.QPRun
import imbrie.QPT2Cover

/-! # QPBXMEx · evaluable expressions of the run's ledger (package BXD, file 2 of 2)

Round QA (2026-12-07), design package **BXD**; design `BX_design.md`, `BX_design2.md`, work order
`BX_workorder.md`, log `QP_BXD_log.md`. File 1 (`QPBXMProv`, frozen) gives every index of the run a
provenance tree `PT`, which has no operator semantics. This file transports, along the same run and
with the same pattern (`Prov.pass`, `Prov.step`, `provW`), an **expression** `Ex L` for every
ordinary record, pending record and atom, and proves that the expression evaluates to the stored
operator (`eval_exAt_ord`, `eval_exAt_pend`, `eval_exAt_atom`). The head of `Spec.expand` is
`eval_exShellAt`: the expression of the actual shell `(i, t)` evaluates to `Weak.A … i t`.

**Constructors** (`BX_design.md` §1, CP2-T §1):
* `leaf` — a start record or atom, or a table created by a strong step (frozen reference);
* `pinch`, `offd` — `g^d = pinch F_g`, `g^off = F_g − g^d`;
* `res` — the residual `R_g`: `F_g` for a refused `g`, else `g^off + [Σ_{t ∈ acc} Â_t, D]` with the
  accepted shells of `g` as children and the reference `D` of the state as data;
* `conj` — carry or release by the step's `T` (`Tall`): `T X T*`;
* `word` — `c • ad_{Â_{t_m}} ⋯ ad_{Â_{t_1}} F_0`;
* `shell` — **in kernel form** (`QLShell.pv_eq_ker`, `Transfer.pull_ofScalar_lift`):
  `c • antisym [κ(u, v) · P(u, v)]` with `κ u v = ker F f t (enc u) (enc v)` the scalar kernel of the
  PV shell and `P` the principal's `offd` node. The connectors are children for provenance; they act
  through `κ` (their `Δ_j`, and all atoms through `gap`), not as operator factors;
* `note` — transparent metadata of a ledger item (clock, grade, weight, sites, extent): every item
  of every state is wrapped in its note, so the cuts of the expansion (frontier stops, S7: masses
  and intervals) can be read off the expression.

Every node is a function of its children's values with data read off the state (`T`, `κ`, `D`,
coefficients). There is no node "the stored operator of index `x`" except at the start and at
tables, so `eval_exAt_*` is a statement with content: each ledger formula of the rule is matched
by its node, through all passes. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPBXM

/-! ## Expressions -/

/-- The kind of a leaf: a record or atom of the start state, or a strong-step table. -/
inductive LeafKind where
  | start
  | table
  /-- the reference `D` of a state (diagonal), used for `[·, D]` -/
  | ref

/-- **Metadata of a ledger item** at the state where it is stored: PX clock, grade, weight, the
physical sites of its booking and of its extent (`base` for pending records, else the booking).
These are the masses and intervals from which the cuts of the expansion are chosen (S7). -/
structure Note (L : ℕ) where
  k : ℕ
  grade : ℕ
  weight : ℝ
  sites : Finset (Fin L)
  ext : Finset (Fin L)

/-- **Expressions** over the operators of the chain of length `L` (see the module doc). -/
inductive Ex (L : ℕ) where
  /-- a leaf: its operator is data -/
  | leaf (k : LeafKind) (X : Op L)
  /-- `pinch e` (the diagonal part) -/
  | pinch (e : Ex L)
  /-- `e − pinch e` -/
  | offd (e : Ex L)
  /-- the residual `R_g`: `e` if refused (`long = true`), else `offd e + [Σ_k sh k, D]` -/
  | res (long : Bool) (e : Ex L) (n : ℕ) (sh : Fin n → Ex L) (D : Op L)
  /-- `T e T*` -/
  | conj (T : Op L) (e : Ex L)
  /-- `c • ad_{sh (m-1)} ⋯ ad_{sh 0} seed` -/
  | word (c : ℝ) (seed : Ex L) (m : ℕ) (sh : Fin m → Ex L)
  /-- `c • antisym [κ ⊙ prin]`, connectors listed as children -/
  | shell (c : ℝ) (κ : Config L → Config L → ℝ) (prin : Ex L) (n : ℕ) (conns : Fin n → Ex L)
  /-- metadata of the ledger item `e` (transparent for `eval`) -/
  | note (m : Note L) (e : Ex L)

namespace Ex
variable {L : ℕ}

/-- **The value of an expression.** -/
def eval : Ex L → Op L
  | .leaf _ X => X
  | .pinch e => PX.pinch (eval e)
  | .offd e => eval e - PX.pinch (eval e)
  | .res lg e _ sh D =>
      if lg then eval e else (eval e - PX.pinch (eval e)) + PX.comm (∑ k, eval (sh k)) D
  | .conj T e => T * eval e * star T
  | .word c s _ sh =>
      ((c : ℝ) : ℂ) • (List.ofFn fun k => eval (sh k)).foldl (fun Y A => PX.comm A Y) (eval s)
  | .shell c κ p _ _ => ((c : ℝ) : ℂ) • PX.antisym (Matrix.of fun u v => (κ u v : ℂ) * eval p u v)
  | .note _ e => eval e

@[simp] theorem eval_note (m : Note L) (e : Ex L) : eval (.note m e) = eval e := rfl

end Ex

open Ex

/-- **Expressions for every index of a state.** -/
structure ExP {L : ℕ} (Y : GState L) where
  ord : Y.st.ord.idx → Ex L
  pend : Y.st.pend.idx → Ex L
  atom : Y.st.aIdx → Ex L

/-- **Soundness**: every expression evaluates to the stored operator. -/
structure ExP.Sound {L : ℕ} {Y : GState L} (e : ExP Y) : Prop where
  ord : ∀ i, eval (e.ord i) = (Y.st.ord.entry i).op
  pend : ∀ q, eval (e.pend q) = (Y.st.pend.entry q).op
  atom : ∀ j, eval (e.atom j) = (Y.st.atom j).op

section Notes
variable {L : ℕ} (Y : GState L)

/-- The note of an ordinary record. -/
def ordNote (i : Y.st.ord.idx) : Note L :=
  ⟨Y.st.k, (Y.st.ord.entry i).grade, (Y.st.ord.entry i).weight,
    Y.st.part.phys (Y.st.ord.entry i).book, Y.st.part.phys (Y.st.ord.entry i).book⟩

/-- The note of a pending record (extent = base). -/
def pendNote (q : Y.st.pend.idx) : Note L :=
  ⟨Y.st.k, (Y.st.pend.entry q).grade, (Y.st.pend.entry q).weight,
    Y.st.part.phys (Y.st.pend.entry q).book, Y.st.part.phys (Y.st.pend.entry q).base⟩

/-- The note of an atom. -/
def atomNote (j : Y.st.aIdx) : Note L :=
  ⟨Y.st.k, (Y.st.atom j).grade, (Y.st.atom j).weight,
    Y.st.part.phys (Y.st.atom j).book, Y.st.part.phys (Y.st.atom j).book⟩

end Notes

/-- The start: every item is a `start` leaf carrying its operator. -/
def ExP.start {L : ℕ} (Y : GState L) : ExP Y where
  ord := fun i => .note (ordNote Y i) (.leaf .start (Y.st.ord.entry i).op)
  pend := fun q => .note (pendNote Y q) (.leaf .start (Y.st.pend.entry q).op)
  atom := fun j => .note (atomNote Y j) (.leaf .start (Y.st.atom j).op)

theorem ExP.sound_start {L : ℕ} (Y : GState L) : (ExP.start Y).Sound :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The shell kernel -/

/-- **The scalar kernel of the shell `(i, t)`** of a state, in sites:
`κ u v = ker F f t (enc u) (enc v)` with the principal's PV frame and cutoff (`QLShell.ker`). -/
def shKer {L : ℕ} (P : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Config L → Config L → ℝ :=
  fun u v => QLShell.ker (Weak.frame X i) (Weak.fd P X i) t (Transfer.enc X.part u)
    (Transfer.enc X.part v)

/-- **The shell in kernel form** (`QLShell.pv_eq_ker`, `Transfer.pull_ofScalar_lift`):
`A_t = antisym [κ ⊙ g^off]`. -/
theorem A_eq_ker {L : ℕ} (P : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Weak.A P X i t =
      PX.antisym (Matrix.of fun u v => (shKer P X i t u v : ℂ) * Weak.goff X i u v) := by
  unfold Weak.A
  rw [QLShell.pv_eq_ker]
  congr 1
  ext u v
  rw [Transfer.pull_ofScalar_lift]
  rfl

/-! ## Transport through the (ZN) weak pass -/

section Pass
variable {L : ℕ} (P : Params) {Y : GState L} (e : ExP Y)

/-- The shell `(i, t)` with coefficient `c`: kernel, principal `offd`, connectors. -/
def shExC (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : Ex L :=
  .shell c (shKer P Y.st i t) (.offd (e.ord i)) t.conns.length (fun k => e.atom (t.conns.get k))

/-- The capped shell `Â_t` (coefficient `cap`). -/
def shEx (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : Ex L :=
  shExC P e (Weak.cap P Y.st i t) i t

/-- The capped shell of an accepted index. -/
def shellEx (x : Weak.AccIx P Y.st) : Ex L := shEx P e x.1.1 x.1.2

/-- The residual `R_g`; its shells are the accepted shells of `g` (in the order of `equivFin`). -/
def resEx (i : Y.st.ord.idx) : Ex L :=
  .res (decide (Weak.IsLong P Y.st i)) (e.ord i) (Weak.acc P Y.st i).card
    (fun k => shEx P e i ((Weak.acc P Y.st i).equivFin.symm k).1) Y.st.D

/-- The expression of a PX seed. -/
def seedEx (s : Weak.Seed P Y.st) : Ex L :=
  match s.1.2 with
  | .unsel => e.ord s.1.1
  | .diag => .pinch (e.ord s.1.1)
  | .off => .offd (e.ord s.1.1)
  | .res => resEx P e s.1.1
  | .long => e.ord s.1.1

/-- The expression of a PX word. -/
def wordEx (w : Weak.Word P Y.st) : Ex L :=
  .word (Weak.coef P Y.st w.2.1.1 w.1) (seedEx P e w.2.1.1) w.1 (fun k => shellEx P e (w.2.1.2 k))

/-- Ordinary records after the pass. -/
def exPassOrd : {i // i ∉ Weak.sel P Y.st} ⊕ OWord P Y.st → Ex L
  | .inl i => e.ord i.1
  | .inr w => wordEx P e w.1

/-- Pending records after the (ZN) pass. -/
def exPassPend : (Y.st.pend.idx ⊕ NewIdx P Y.st) ⊕ ZWord P Y.st → Ex L
  | .inl (.inl q) => e.pend q
  | .inl (.inr (.inl i)) => resEx P e i.1
  | .inl (.inr (.inr (.inl w))) => wordEx P e w.1
  | .inl (.inr (.inr (.inr w))) =>
      .word ((1 : ℝ) / w.1.factorial) (e.pend w.seed) w.1 (fun k => shellEx P e (w.shells k))
  | .inr z => .word z.coef (resEx P e z.seed) z.1 (fun k => shellEx P e (z.shells k))

/-- Atoms after the pass. -/
def exPassAtom : Y.st.aIdx ⊕ {i // i ∈ Weak.short P Y.st} → Ex L
  | .inl j => e.atom j
  | .inr i => .pinch (e.ord i.1)

/-- **Expressions through the rule's weak pass** `gpassZ` (the pattern of `Prov.pass`). -/
def ExP.pass : ExP (gpassZ P Y) where
  ord := fun x => .note (ordNote (gpassZ P Y) x) (exPassOrd P e x)
  pend := fun x => .note (pendNote (gpassZ P Y) x) (exPassPend P e x)
  atom := fun x => .note (atomNote (gpassZ P Y) x) (exPassAtom P e x)

variable {P e}

theorem eval_shExC (h : e.Sound) (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    eval (shExC P e c i t) = ((c : ℝ) : ℂ) • Weak.A P Y.st i t := by
  rw [A_eq_ker]
  show ((c : ℝ) : ℂ) • PX.antisym (Matrix.of fun u v =>
      (shKer P Y.st i t u v : ℂ) * (eval (e.ord i) - PX.pinch (eval (e.ord i))) u v) = _
  rw [h.ord i]
  rfl

theorem eval_shEx (h : e.Sound) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    eval (shEx P e i t) = Weak.Ahat P Y.st i t :=
  eval_shExC h _ i t

theorem eval_resEx (h : e.Sound) (i : Y.st.ord.idx) : eval (resEx P e i) = Weak.R P Y.st i := by
  unfold resEx Weak.R
  rw [eval]
  by_cases hl : Weak.IsLong P Y.st i
  · simp only [hl, decide_true, ↓reduceIte, h.ord i]
  · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, h.ord i, eval_shEx h]
    have hs : ∑ k, Weak.Ahat P Y.st i ((Weak.acc P Y.st i).equivFin.symm k).1 = Weak.Aghat P Y.st i := by
      rw [Weak.Aghat, ← Finset.sum_coe_sort (Weak.acc P Y.st i)]
      exact Equiv.sum_comp (Weak.acc P Y.st i).equivFin.symm (fun x => Weak.Ahat P Y.st i x.1)
    rw [hs]
    rfl

/-- A word node over accepted shells evaluates to `c • nest`. -/
theorem eval_word_nest (h : e.Sound) (c : ℝ) (se : Ex L) {m : ℕ} (ws : Fin m → Weak.AccIx P Y.st) :
    eval (.word c se m (fun k => shellEx P e (ws k))) =
      ((c : ℝ) : ℂ) • Weak.nest P Y.st (eval se) ws := by
  have hl : (List.ofFn fun k => eval (shellEx P e (ws k))) =
      (List.ofFn ws).map fun t => Weak.Ahat P Y.st t.1.1 t.1.2 := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => eval_shEx h _ _)
  rw [eval, Weak.nest, hl, List.foldl_map]

theorem eval_seedEx (h : e.Sound) (s : Weak.Seed P Y.st) :
    eval (seedEx P e s) = Weak.sOp P Y.st s := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · show PX.pinch (eval (e.ord i)) = _
    rw [h.ord i]; rfl
  · show eval (e.ord i) - PX.pinch (eval (e.ord i)) = _
    rw [h.ord i]; rfl
  · exact eval_resEx h i
  · exact h.ord i

theorem eval_wordEx (h : e.Sound) (w : Weak.Word P Y.st) :
    eval (wordEx P e w) = Weak.wOp P Y.st w := by
  rw [wordEx, eval_word_nest h, eval_seedEx h]
  rfl

/-- **Soundness is transported through the (ZN) pass.** -/
theorem ExP.Sound.pass (h : e.Sound) : (e.pass P).Sound where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact eval_wordEx h w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact eval_resEx h i.1
    · exact eval_wordEx h w.1
    · show eval (.word _ (e.pend w.seed) w.1 (fun k => shellEx P e (w.shells k))) = QWord.op w
      rw [eval_word_nest h, h.pend]
      rfl
    · show eval (.word z.coef (resEx P e z.seed) z.1 (fun k => shellEx P e (z.shells k))) =
        ZWord.op z
      rw [eval_word_nest h, eval_resEx h]
      rfl
  atom := by
    rintro (j | i)
    · exact h.atom j
    · show PX.pinch (eval (e.ord i.1)) = _
      rw [h.ord i.1]; rfl

end Pass

/-! ## Transport through a gated step -/

section Step
variable {L : ℕ} {Z : GState L} (e : ExP Z) (g : GData Z)

/-- Ordinary records after a gated step: carried ones and released pending ones, conjugated. -/
def exStepOrd : Z.st.ord.idx ⊕ g.Rel → Ex L
  | .inl i => .conj (g.Tall : Op L) (e.ord i)
  | .inr q => .conj (g.Tall : Op L) (e.pend q.1)

/-- Atoms after a gated step: unassigned ones (rebooked, same operator); new tables (leaves). -/
def exStepAtom : {j // g.asgA j = none} ⊕ g.tIdx → Ex L
  | .inl j => e.atom j.1
  | .inr τ => .leaf .table (g.toStrongData.Ftab τ)

/-- **Expressions through a gated step** `GData.out` (the pattern of `Prov.step`). -/
def ExP.step : ExP g.out where
  ord := fun x => .note (ordNote g.out x) (exStepOrd e g x)
  pend := fun q : g.Stay => .note (pendNote g.out q) (.conj (g.Tall : Op L) (e.pend q.1))
  atom := fun x => .note (atomNote g.out x) (exStepAtom e g x)

variable {e}

/-- **Soundness is transported through a gated step.** -/
theorem ExP.Sound.step (h : e.Sound) : (e.step g).Sound where
  ord := by
    rintro (i | q)
    · show (g.Tall : Op L) * eval (e.ord i) * star (g.Tall : Op L) = _
      rw [h.ord i]; rfl
    · show (g.Tall : Op L) * eval (e.pend q.1) * star (g.Tall : Op L) = _
      rw [h.pend q.1]; rfl
  pend := by
    intro q
    show (g.Tall : Op L) * eval (e.pend q.1) * star (g.Tall : Op L) = _
    rw [h.pend q.1]; rfl
  atom := by
    rintro (j | τ)
    · exact h.atom j.1
    · rfl

end Step

/-! ## The run -/

section Run
variable {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
  (Y0 : GState L) (R0 : PP.Reg)

/-- **The expressions of the rule's run** `runStW` from `(Y0, R0)` (the pattern of `provW`). -/
def exW : ∀ j : ℕ, ExP (runStW P par D gate Y0 R0 j).1
  | 0 => ExP.start Y0
  | j + 1 => ((exW j).pass P).step
      (safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2)

theorem sound_exW : ∀ j : ℕ, (exW P par D gate Y0 R0 j).Sound
  | 0 => ExP.sound_start Y0
  | j + 1 => ((sound_exW j).pass).step _

end Run

/-- **The expressions of the canonical run of a rule family** (the pattern of `provAt`). -/
def exAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : ExP (F.runAt γ ω L j).1 :=
  exW (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j

theorem sound_exAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : (exAt F γ ω L j).Sound :=
  sound_exW _ _ _ _ _ _ j

/-- **`eval = op`** for the ordinary records of the canonical run. -/
theorem eval_exAt_ord (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) :
    eval ((exAt F γ ω L j).ord i) = ((QPT2Cover.St F γ ω L j).ord.entry i).op :=
  (sound_exAt F γ ω L j).ord i

/-- **`eval = op`** for the pending records of the canonical run. -/
theorem eval_exAt_pend (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (q : (QPT2Cover.St F γ ω L j).pend.idx) :
    eval ((exAt F γ ω L j).pend q) = ((QPT2Cover.St F γ ω L j).pend.entry q).op :=
  (sound_exAt F γ ω L j).pend q

/-- **`eval = op`** for the atoms of the canonical run. -/
theorem eval_exAt_atom (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (a : (QPT2Cover.St F γ ω L j).aIdx) :
    eval ((exAt F γ ω L j).atom a) = ((QPT2Cover.St F γ ω L j).atom a).op :=
  (sound_exAt F γ ω L j).atom a

/-- **The expression of the actual (uncapped) shell `A_t`** of the record `i` after `j` steps:
coefficient `1`, kernel, the principal's expression, connectors. This is the root of the
expansion in `Spec.expand`. -/
def exShellAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) : Ex L :=
  shExC (F.Pr γ ω) (exAt F γ ω L j) 1 i t

/-- **The root identity of `Spec.expand`**: the shell's expression evaluates to `Weak.A`. -/
theorem eval_exShellAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    eval (exShellAt F γ ω L j i t) = Weak.A (F.Pr γ ω) (QPT2Cover.St F γ ω L j) i t := by
  rw [exShellAt, eval_shExC (sound_exAt F γ ω L j)]
  simp only [Complex.ofReal_one, one_smul]

end QPBXM
