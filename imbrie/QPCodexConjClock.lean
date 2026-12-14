import imbrie.QPBXTermsCRun
import imbrie.QPRun
import imbrie.QPBXTerms

/-! # Clocks of the exposed conjugations in an actual run

A trace records the step that supplied each exposed rotation. Clocks decrease
strictly at conjugations along each branch. At a shell, the children start
at the shell's own clock. Opaque residuals have no exposed ports in rule 2.
The trace is constructed as the physical run is built. -/

set_option autoImplicit false
noncomputable section
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXT QPBXTC

namespace QPCodex

variable {L : ℕ}

/-- An annotation of an expression by step numbers in a fixed sequence of rotations. -/
def RotationTrace (T : ℕ → Op L) (b : ℕ) : CEx L → Type
  | .tex _ | .leaf .. | .res .. => Unit
  | .pinch e | .offd e | .note _ e => RotationTrace T b e
  | .conj U e => (s : ℕ) × (PLift (s < b ∧ U = T s) × RotationTrace T s e)
  | .word _ e m sh => RotationTrace T b e × ((k : Fin m) → RotationTrace T b (sh k))
  | .shell σ _ _ e n _ cs => PLift (σ.clock ≤ b) × RotationTrace T σ.clock e ×
      ((k : Fin n) → RotationTrace T σ.clock (cs k))

private def later {T : ℕ → Op L} {b b' : ℕ} (h : b ≤ b') :
    (e : CEx L) → RotationTrace T b e → RotationTrace T b' e
  | .tex _, _ | .leaf .., _ | .res .., _ => ()
  | .pinch e, x | .offd e, x | .note _ e, x => later h e x
  | .conj _ _, ⟨s, hs, x⟩ => ⟨s, ⟨lt_of_lt_of_le hs.down.1 h, hs.down.2⟩, x⟩
  | .word _ e _ sh, ⟨x, xs⟩ => ⟨later h e x, fun k => later h (sh k) (xs k)⟩
  | .shell .., ⟨hs, x⟩ => ⟨⟨hs.down.trans h⟩, x⟩

private structure LedgerTrace (T : ℕ → Op L) (j : ℕ) {Y : GState L} (e : CExP Y) where
  ord : ∀ i, RotationTrace T j (e.ord i)
  pend : ∀ q, RotationTrace T j (e.pend q)
  atom : ∀ a, RotationTrace T j (e.atom a)

section Pass
variable {T : ℕ → Op L} (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}
  (h : LedgerTrace T j e)

private def shellTrace (x : Weak.AccIx P Y.st) : RotationTrace T j (cshellEx P j e x) :=
  ⟨⟨le_rfl⟩, h.ord x.1.1, fun _ => h.atom _⟩

private def seedTrace (s : Weak.Seed P Y.st) : RotationTrace T j (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact ()
  · exact h.ord i

private def wordTrace (w : Weak.Word P Y.st) : RotationTrace T j (cwordEx P j e w) :=
  ⟨seedTrace P j h _, fun k => shellTrace P j h (w.2.1.2 k)⟩

private def passTrace : LedgerTrace T j (e.pass P j) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact wordTrace P j h w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact ()
    · exact wordTrace P j h w.1
    · exact ⟨h.pend _, fun k => shellTrace P j h (w.shells k)⟩
    · exact ⟨(), fun k => shellTrace P j h (z.shells k)⟩
  atom := by
    rintro (a | i)
    · exact h.atom a
    · exact h.ord i.1
end Pass

private def stepTrace {T : ℕ → Op L} {j : ℕ} {Z : GState L} {e : CExP Z}
    (g : GData Z) (hg : (g.Tall : Op L) = T j) (h : LedgerTrace T j e) :
    LedgerTrace T (j + 1) (e.step g) where
  ord := by
    rintro (i | q)
    · exact ⟨j, ⟨Nat.lt_succ_self j, hg⟩, h.ord i⟩
    · exact ⟨j, ⟨Nat.lt_succ_self j, hg⟩, h.pend q.1⟩
  pend q := ⟨j, ⟨Nat.lt_succ_self j, hg⟩, h.pend q.1⟩
  atom := by
    rintro (a | τ)
    · exact later (Nat.le_succ j) _ (h.atom a.1)
    · exact ()

/-- The rotation of the actual step from clock `s` to clock `s + 1`. -/
abbrev runRotation (F : RuleFam) (γ : ℝ) (ω : Disorder) (L s : ℕ) : Op L :=
  (safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (F.runAt γ ω L s).1 (F.runAt γ ω L s).2).Tall

private def ledgerTrace (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    ∀ j, LedgerTrace (runRotation F γ ω L) j (texCAt F γ ω L j)
  | 0 => ⟨fun _ => (), fun _ => (), fun _ => ()⟩
  | j + 1 => stepTrace _ rfl (passTrace (F.Pr γ ω) j (ledgerTrace F γ ω L j))

/-- The actual root and every exposed descendant have a trace in the physical
rotation sequence. This construction works for every rule and every sample. -/
def rotationTrace_texShellAtC (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    RotationTrace (runRotation F γ ω L) j (texShellAtC F γ ω L j i t) :=
  ⟨⟨le_rfl⟩, (ledgerTrace F γ ω L j).ord i, fun _ => ()⟩

/-- Every exposed conjugation has the stated property at its trace clock. -/
noncomputable def RotationTrace.AllAt {T : ℕ → Op L} (P : ℕ → CEx L → Prop) {b : ℕ} :
    (e : CEx L) → RotationTrace T b e → Prop
  | .tex _, _ | .leaf .., _ | .res .., _ => True
  | .pinch e, tr | .offd e, tr | .note _ e, tr => AllAt P e tr
  | .conj _ e, ⟨s, _, tr⟩ => P s e ∧ AllAt P e tr
  | .word _ e _ sh, ⟨tr, trs⟩ => AllAt P e tr ∧ ∀ k, AllAt P (sh k) (trs k)
  | .shell _ _ _ e _ _ cs, ⟨_, tr, trs⟩ => AllAt P e tr ∧ ∀ k, AllAt P (cs k) (trs k)

private theorem allAt_later {T : ℕ → Op L} (P : ℕ → CEx L → Prop) {b b' : ℕ}
    (h : b ≤ b') : ∀ (e : CEx L) (tr : RotationTrace T b e),
    RotationTrace.AllAt P e tr → RotationTrace.AllAt P e (later h e tr)
  | .tex _, _, _ | .leaf .., _, _ | .res .., _, _ => trivial
  | .pinch e, tr, ht | .offd e, tr, ht | .note _ e, tr, ht => allAt_later P h e tr ht
  | .conj _ _, ⟨_, _, _⟩, ht => ht
  | .word _ e _ sh, ⟨tr, trs⟩, ht =>
      ⟨allAt_later P h e tr ht.1, fun k => allAt_later P h (sh k) (trs k) (ht.2 k)⟩
  | .shell .., ⟨_, _, _⟩, ht => ht

private structure LedgerAllAt {T : ℕ → Op L} (P : ℕ → CEx L → Prop) {j : ℕ}
    {Y : GState L} {e : CExP Y} (h : LedgerTrace T j e) : Prop where
  ord : ∀ i, RotationTrace.AllAt P (e.ord i) (h.ord i)
  pend : ∀ i, RotationTrace.AllAt P (e.pend i) (h.pend i)
  atom : ∀ i, RotationTrace.AllAt P (e.atom i) (h.atom i)

private theorem passAllAt {T : ℕ → Op L} (P : ℕ → CEx L → Prop) (A : Params) (j : ℕ)
    {Y : GState L} {e : CExP Y} (h : LedgerTrace T j e) (hh : LedgerAllAt P h) :
    LedgerAllAt P (passTrace A j h) := by
  have shell (x : Weak.AccIx A Y.st) : RotationTrace.AllAt P (cshellEx A j e x) (shellTrace A j h x) :=
    ⟨hh.ord _, fun _ => hh.atom _⟩
  have seed (s : Weak.Seed A Y.st) : RotationTrace.AllAt P (cseedEx A j e s) (seedTrace A j h s) := by
    obtain ⟨⟨i, κ⟩, hv⟩ := s
    cases κ <;> first | exact hh.ord i | trivial
  have word (w : Weak.Word A Y.st) : RotationTrace.AllAt P (cwordEx A j e w) (wordTrace A j h w) :=
    ⟨seed _, fun k => shell _⟩
  constructor
  · rintro (i | w)
    · exact hh.ord i.1
    · exact word w.1
  · rintro ((q | i | w | w) | z)
    · exact hh.pend q
    · trivial
    · exact word w.1
    · exact ⟨hh.pend _, fun k => shell _⟩
    · exact ⟨trivial, fun k => shell _⟩
  · rintro (a | i)
    · exact hh.atom a
    · exact hh.ord i.1

private theorem stepAllAt {T : ℕ → Op L} (P : ℕ → CEx L → Prop) {j : ℕ}
    {Z : GState L} {e : CExP Z} (g : GData Z) (hg : (g.Tall : Op L) = T j)
    (h : LedgerTrace T j e) (hh : LedgerAllAt P h)
    (ho : ∀ i, P j (e.ord i)) (hp : ∀ q : g.Stay, P j (e.pend q.1))
    (hr : ∀ q : g.Rel, P j (e.pend q.1)) : LedgerAllAt P (stepTrace g hg h) := by
  constructor
  · rintro (i | q)
    · exact ⟨ho i, hh.ord i⟩
    · exact ⟨hr q, hh.pend q.1⟩
  · intro q
    exact ⟨hp q, hh.pend q.1⟩
  · rintro (a | τ)
    · exact allAt_later P _ _ _ (hh.atom a.1)
    · trivial

/-- The assumption applies to each operand that the actual step conjugates. -/
theorem allAt_texShellAtC (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)
    (P : ℕ → CEx L → Prop)
    (ho : ∀ s, ∀ i, P s (((texCAt F γ ω L s).pass (F.Pr γ ω) s).ord i))
    (hp : ∀ s, ∀ q,
      (safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
        (F.runAt γ ω L s).1 (F.runAt γ ω L s).2).asgQ q = none →
      P s (((texCAt F γ ω L s).pass (F.Pr γ ω) s).pend q))
    (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    RotationTrace.AllAt P (texShellAtC F γ ω L j i t)
      (rotationTrace_texShellAtC F γ ω L j i t) := by
  have ledger : ∀ s, LedgerAllAt P (ledgerTrace F γ ω L s) := by
    intro s
    induction s with
    | zero =>
      constructor <;> intro i <;> trivial
    | succ s ih =>
      apply stepAllAt P _ rfl _ (passAllAt P _ _ _ ih)
      · exact ho s
      · intro q
        exact hp s q.1 q.2.1
      · intro q
        exact hp s q.1 q.2.1
  exact ⟨(ledger j).ord i, fun _ => trivial⟩

end QPCodex
