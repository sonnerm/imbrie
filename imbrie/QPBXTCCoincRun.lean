import imbrie.QPBXTCCoincCore
import imbrie.QPBXMEx
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCLinkRun

/-! # QPBXTCCoincRun · `NC` along the run, from one note inequality per pass (C5 residuals)

Round QA (2026-12-08), log `QP_TCCOINC_log.md`.

**Theorem (`nc_run`).** Along the rule's (ZN) run, every ledger expression of every state satisfies
`NC` (no stamp has an `offd`-occurrence of itself below it), provided at every pass the creation
note of every new word differs from the note `ordNote Y g` of each of its colleagues `g` (and, for
an `off`-seeded word, from the note of its seed): `PassNC P Y`. Nothing else is assumed: every
other collision is excluded by the clock (`CK`: `offd`-notes inside the ledger of a state at clock
`k` have clock `< k`; stamps of a pass have clock `k`, stamps of a step `k + 1`).

**Consequences** (`spine_of_passNC`, `coinc_of_passNC`): for every rule family and every `θ`,
`QPBXTCLink.SpineStmt F γ` and `QPBXTCLink.CoincStmt F γ θ` follow from `PassNC` at every pass of
the canonical run (on the unit box). No legality hypothesis is needed for this reduction. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPBXM QPBXTC QPBXTCLink

namespace QPBXTCCoinc

variable {L : ℕ}

/-! ## 1. Ledger invariants and the pass hypothesis -/

/-- `NC` for every expression of a ledger. -/
structure NCP {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, NC (e.ord i)
  pend : ∀ q, NC (e.pend q)
  atom : ∀ a, NC (e.atom a)

/-- `CK b` for every expression of a ledger. -/
structure CKP (b : ℕ) {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, CK b (e.ord i)
  pend : ∀ q, CK b (e.pend q)
  atom : ∀ a, CK b (e.atom a)

/-- **The note inequality of a pass**: the creation note of every new word differs from the note
of each of its colleagues, and an `off`-seeded word's from the note of its seed. -/
structure PassNC (P : Params) (Y : GState L) : Prop where
  ow : ∀ (w : OWord P Y.st) (k : Fin w.1.1),
    ordNote (gpassZ P Y) (.inr w) ≠ ordNote Y (w.1.2.1.2 k).1.1
  off : ∀ w : OWord P Y.st, w.1.2.1.1.1.2 = .off →
    ordNote (gpassZ P Y) (.inr w) ≠ ordNote Y w.1.2.1.1.1.1
  rw : ∀ (w : RWord P Y.st) (k : Fin w.1.1),
    pendNote (gpassZ P Y) (.inl (.inr (.inr (.inl w)))) ≠ ordNote Y (w.1.2.1.2 k).1.1
  qw : ∀ (w : QWord P Y.st) (k : Fin w.1),
    pendNote (gpassZ P Y) (.inl (.inr (.inr (.inr w)))) ≠ ordNote Y (w.shells k).1.1
  zw : ∀ (z : ZWord P Y.st) (k : Fin z.1),
    pendNote (gpassZ P Y) (.inr z) ≠ ordNote Y (z.shells k).1.1

/-! ## 2. Occurrences in the expressions of a pass -/

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} (e : CExP Y)

/-- An occurrence in an old expression of the ledger. -/
def Old (m : Note L) : Prop :=
  (∃ i, OccS (e.ord i) m) ∨ (∃ q, OccS (e.pend q) m) ∨ ∃ a, OccS (e.atom a) m

variable {P j e}

theorem old_lt {b : ℕ} (hck : CKP b e) {m : Note L} (h : Old e m) : m.k < b := by
  rcases h with ⟨i, h⟩ | ⟨q, h⟩ | ⟨a, h⟩
  · exact hck.ord i m h
  · exact hck.pend q m h
  · exact hck.atom a m h

/-- Occurrences in `offd (e.ord g)`: the note of `g`, or an old one. -/
theorem occS_offd_ord (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) (g : Y.st.ord.idx)
    {m : Note L} (h : OccS (.offd (e.ord g)) m) : m = ordNote Y g ∨ Old e m := by
  rcases occS_offd h with ⟨e', he'⟩ | h
  · obtain ⟨b, hb⟩ := hon g
    rw [hb] at he'
    injection he' with h1
    exact Or.inl h1.symm
  · exact Or.inr (Or.inl ⟨g, h⟩)

/-- **Occurrences in a word made of the pass's shells**: in the seed, the note of a colleague, or
an old one. -/
theorem occS_wordSh (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) {c : ℝ} {S : CEx L}
    {n : ℕ} (ws : Fin n → Weak.AccIx P Y.st) {m : Note L}
    (h : OccS (.word c S n (fun k => cshellEx P j e (ws k))) m) :
    OccS S m ∨ (∃ k, m = ordNote Y (ws k).1.1) ∨ Old e m := by
  rcases occS_word h with h | ⟨k, σ, c', κ0, prin, n', nums, cs, hk, ho⟩
  · exact Or.inl h
  · simp only [cshellEx, cshEx, cshExC] at hk
    cases hk
    rcases ho with ho | ⟨k', ho⟩
    · rcases occS_offd_ord hon _ ho with h1 | h1
      · exact Or.inr (Or.inl ⟨k, h1⟩)
      · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, ho⟩)))

/-- Occurrences in a seed: an old one, or the note of an `off` seed. -/
theorem occS_seed (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) (s : Weak.Seed P Y.st)
    {m : Note L} (h : OccS (cseedEx P j e s) m) :
    Old e m ∨ (s.1.2 = .off ∧ m = ordNote Y s.1.1) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact Or.inl (Or.inl ⟨i, h⟩)
  · exact Or.inl (Or.inl ⟨i, occS_pinch h⟩)
  · rcases occS_offd_ord hon i h with h1 | h1
    · exact Or.inr ⟨rfl, h1⟩
    · exact Or.inl h1
  · exact absurd h not_occS_res
  · exact Or.inl (Or.inl ⟨i, h⟩)

/-- Occurrences in a PX word. -/
theorem occS_cword (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) (w : Weak.Word P Y.st)
    {m : Note L} (h : OccS (cwordEx P j e w) m) :
    Old e m ∨ (w.2.1.1.1.2 = .off ∧ m = ordNote Y w.2.1.1.1.1) ∨
      ∃ k, m = ordNote Y (w.2.1.2 k).1.1 := by
  rcases occS_wordSh hon w.2.1.2 h with h | h | h
  · rcases occS_seed hon _ h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-! ### `NC` of the new expressions -/

theorem nc_note_of {M : Note L} {X : CEx L} (hX : NC X) (h : ∀ m, OccS X m → m ≠ M) :
    NC (.note M X) :=
  .note hX fun p q ho => h M ⟨p, q, ho⟩ rfl

theorem nc_seed (hnc : NCP e) (s : Weak.Seed P Y.st) : NC (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hnc.ord i
  · exact .pinch (hnc.ord i)
  · exact .offd (hnc.ord i)
  · exact .res _ _ _ _ _
  · exact hnc.ord i

theorem nc_shells (hnc : NCP e) {n : ℕ} (ws : Fin n → Weak.AccIx P Y.st) :
    NCL (List.ofFn fun k => cshellEx P j e (ws k)) :=
  ncl_ofFn fun _ => .shell (.offd (hnc.ord _)) (ncl_ofFn fun _ => hnc.atom _)

theorem nc_cword (hnc : NCP e) (w : Weak.Word P Y.st) : NC (cwordEx P j e w) :=
  .word (nc_seed hnc _) (nc_shells hnc _)

theorem ne_of_lt_k {m M : Note L} (h : m.k < M.k) : m ≠ M := by
  rintro rfl; exact lt_irrefl _ h

/-! ### The pass -/

/-- **`CK` through the pass**: the new `offd`-notes are notes of the input state (clock `k`). -/
theorem ckp_pass (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) (hck : CKP Y.st.k e) :
    CKP (Y.st.k + 1) (e.pass P j) := by
  have hold : ∀ m, Old e m → m.k < Y.st.k + 1 := fun m h => Nat.lt_succ_of_lt (old_lt hck h)
  have hword : ∀ (w : Weak.Word P Y.st) m, OccS (cwordEx P j e w) m → m.k < Y.st.k + 1 := by
    intro w m h
    rcases occS_cword hon w h with h | ⟨-, rfl⟩ | ⟨k, rfl⟩
    · exact hold m h
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_self _
  have hsh : ∀ {c : ℝ} {S : CEx L} {n : ℕ} (ws : Fin n → Weak.AccIx P Y.st),
      CK (Y.st.k + 1) S → CK (Y.st.k + 1) (.word c S n (fun k => cshellEx P j e (ws k))) := by
    intro c S n ws hS m h
    rcases occS_wordSh hon ws h with h | ⟨k, rfl⟩ | h
    · exact hS m h
    · exact Nat.lt_succ_self _
    · exact hold m h
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | w) m h
    · exact hold m (Or.inl ⟨i.1, occS_note h⟩)
    · exact hword w.1 m (occS_note h)
  · rintro ((q | i | w | w) | z) m h
    · exact hold m (Or.inr (Or.inl ⟨q, occS_note h⟩))
    · exact absurd (occS_note h) not_occS_res
    · exact hword w.1 m (occS_note h)
    · exact hsh w.shells (fun m h => hold m (Or.inr (Or.inl ⟨_, h⟩))) m (occS_note h)
    · exact hsh z.shells (fun m h => absurd h not_occS_res) m (occS_note h)
  · rintro (a | i) m h
    · exact hold m (Or.inr (Or.inr ⟨a, occS_note h⟩))
    · exact hold m (Or.inl ⟨i.1, occS_pinch (occS_note h)⟩)

/-- **`NC` through the pass**, from the note inequality `PassNC`. -/
theorem ncp_pass (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) (hck : CKP Y.st.k e)
    (hnc : NCP e) (hP : PassNC P Y) : NCP (e.pass P j) := by
  have hold : ∀ M : Note L, M.k = Y.st.k → ∀ m, Old e m → m ≠ M := fun M hM m h =>
    ne_of_lt_k (hM ▸ old_lt hck h)
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | w)
    · exact nc_note_of (hnc.ord i.1) fun m h => hold _ rfl m (Or.inl ⟨i.1, h⟩)
    · refine nc_note_of (nc_cword hnc w.1) fun m h => ?_
      rcases occS_cword hon w.1 h with h | ⟨hk, rfl⟩ | ⟨k, rfl⟩
      · exact hold _ rfl m h
      · exact (hP.off w hk).symm
      · exact (hP.ow w k).symm
  · rintro ((q | i | w | w) | z)
    · exact nc_note_of (hnc.pend q) fun m h => hold _ rfl m (Or.inr (Or.inl ⟨q, h⟩))
    · exact nc_note_of (.res _ _ _ _ _) fun m h => absurd h not_occS_res
    · refine nc_note_of (nc_cword hnc w.1) fun m h => ?_
      rcases occS_cword hon w.1 h with h | ⟨hk, rfl⟩ | ⟨k, rfl⟩
      · exact hold _ rfl m h
      · exfalso
        have h2 := w.2
        rw [hk] at h2
        exact h2 rfl
      · exact (hP.rw w k).symm
    · refine nc_note_of (.word (hnc.pend _) (nc_shells hnc _)) fun m h => ?_
      rcases occS_wordSh hon w.shells h with h | ⟨k, rfl⟩ | h
      · exact hold _ rfl m (Or.inr (Or.inl ⟨_, h⟩))
      · exact (hP.qw w k).symm
      · exact hold _ rfl m h
    · refine nc_note_of (.word (.res _ _ _ _ _) (nc_shells hnc _)) fun m h => ?_
      rcases occS_wordSh hon z.shells h with h | ⟨k, rfl⟩ | h
      · exact absurd h not_occS_res
      · exact (hP.zw z k).symm
      · exact hold _ rfl m h
  · rintro (a | i)
    · exact nc_note_of (hnc.atom a) fun m h => hold _ rfl m (Or.inr (Or.inr ⟨a, h⟩))
    · exact nc_note_of (.pinch (hnc.ord i.1)) fun m h => hold _ rfl m (Or.inl ⟨i.1, occS_pinch h⟩)

end Pass

/-! ## 3. The gated step -/

section Step
variable {Z : GState L} (g : GData Z) (e : CExP Z)

theorem ckp_step {b : ℕ} (hck : CKP b e) (hb : b ≤ g.out.st.k) : CKP g.out.st.k (e.step g) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | q) m h
    · exact lt_of_lt_of_le (hck.ord i m (occS_conj (occS_note h))) hb
    · exact lt_of_lt_of_le (hck.pend q.1 m (occS_conj (occS_note h))) hb
  · intro q m h
    exact lt_of_lt_of_le (hck.pend q.1 m (occS_conj (occS_note h))) hb
  · rintro (a | τ) m h
    · exact lt_of_lt_of_le (hck.atom a.1 m (occS_note h)) hb
    · exact absurd (occS_note h) not_occS_leaf

theorem ncp_step {b : ℕ} (hck : CKP b e) (hb : b ≤ g.out.st.k) (hnc : NCP e) :
    NCP (e.step g) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | q)
    · exact nc_note_of (.conj (hnc.ord i)) fun m h =>
        ne_of_lt_k (lt_of_lt_of_le (hck.ord i m (occS_conj h)) hb)
    · exact nc_note_of (.conj (hnc.pend q.1)) fun m h =>
        ne_of_lt_k (lt_of_lt_of_le (hck.pend q.1 m (occS_conj h)) hb)
  · intro q
    exact nc_note_of (.conj (hnc.pend q.1)) fun m h =>
      ne_of_lt_k (lt_of_lt_of_le (hck.pend q.1 m (occS_conj h)) hb)
  · rintro (a | τ)
    · exact nc_note_of (hnc.atom a.1) fun m h =>
        ne_of_lt_k (lt_of_lt_of_le (hck.atom a.1 m h) hb)
    · exact nc_note_of (.leaf _ _) fun m h => absurd h not_occS_leaf

end Step

/-! ## 4. The run -/

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

theorem ncp_start : NCP (CExP.start Y0) where
  ord _ := nc_note_of (.leaf _ _) fun _ h => absurd h not_occS_leaf
  pend _ := nc_note_of (.leaf _ _) fun _ h => absurd h not_occS_leaf
  atom _ := nc_note_of (.leaf _ _) fun _ h => absurd h not_occS_leaf

theorem ckp_start (b : ℕ) : CKP b (CExP.start Y0) where
  ord _ _ h := absurd (occS_note h) not_occS_leaf
  pend _ _ h := absurd (occS_note h) not_occS_leaf
  atom _ _ h := absurd (occS_note h) not_occS_leaf

/-- **`NC` and `CK` along the run**, from `PassNC` at every pass. -/
theorem nc_run (hP : ∀ j, PassNC P (runStW P par D gate Y0 R0 j).1) :
    ∀ j, NCP (texCW P par D gate Y0 R0 j) ∧
      CKP (runStW P par D gate Y0 R0 j).1.st.k (texCW P par D gate Y0 R0 j)
  | 0 => ⟨ncp_start Y0, ckp_start Y0 _⟩
  | j + 1 => by
    obtain ⟨hnc, hck⟩ := nc_run hP j
    have hon := onote_run P par D gate Y0 R0 j
    have hnc' := ncp_pass (j := j) hon hck hnc (hP j)
    have hck' := ckp_pass (P := P) (j := j) hon hck
    exact ⟨ncp_step _ _ hck' le_rfl hnc', ckp_step _ _ hck' le_rfl⟩

end Run

/-! ## 5. The two residuals of TREE-LINK -/

section Canon
variable (F : QPRun.RuleFam) (γ : ℝ)

/-- **`PassNC` at every pass of the canonical run on the unit box.** -/
def PassNCStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → ∀ j, PassNC (F.Pr γ ω) (F.runAt γ ω L j).1

variable {F γ}

theorem nc_root (h : PassNCStmt F γ) {L : ℕ} {ω : Disorder} (hω : AJGood.UnitBox ω) (j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) : NC (rootE F γ L ω j i) :=
  ((nc_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) (h L ω hω) j).1.ord i)

/-- **`SpineStmt` from `PassNC`** (every family). -/
theorem spine_of_passNC (h : PassNCStmt F γ) : SpineStmt F γ := by
  intro L ω j i t hf q m _ ho _
  exact not_spine_of_nc (nc_root h hf.1 j i) ho

/-- **`CoincStmt` from `PassNC`** (every family, every `θ`): the situation is impossible. -/
theorem coinc_of_passNC (h : PassNCStmt F γ) (θ : ℝ) : CoincStmt F γ θ := by
  intro L ω j i t hf q m _ ho _ _ _ q' _ ho' _ hpr
  exact (nc_pair (nc_root h hf.1 j i) ho ho' hpr).elim

end Canon

end QPBXTCCoinc
