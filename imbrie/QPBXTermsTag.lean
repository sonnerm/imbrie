import imbrie.QPBXTerms
import imbrie.QPBXMEx
import imbrie.QPBXMProv
import imbrie.QPRun

/-! # QPBXTermsTag · the tagged expressions of the run (package TAG; frozen + proved)

Round QA (2026-12-08), BX ladder step 5 (TERMS); `BX_workorder2.md`.

The transport of `QPBXMEx` (`ExP.pass`, `ExP.step`, `exW`, `exAt`) repeated with values in
`QPBXT.TEx L`: every shell node formed at the run index `j` gets its tag `sinfo P j Y i t`
(run index, shape, principal grade, window `δ`, label sites = the largest window, the row windows).
**Proved:** `forget_texW`/`forget_texAt` — dropping the tags gives `exW`/`exAt` exactly — hence
`teval_texShellAt : teval (texShellAt …) = Weak.A …` (the root of `Spec.expand` for tagged terms). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM

namespace QPBXT

open TEx

/-! ## Row windows -/

/-- **The depth pairs `(l, r)` of the gaps of a shell, in kernel order** (`QLShell.ker`):
`base` `(0,0)`; `oneL l` `(l+1,0), (l,0)`; `oneR r` `(0,r+1), (0,r)`; `mixD l r` `(l+1,r+1), (l+1,r)`;
`mixBC l r` `(l+1,r+1), (l,r), (l,r+1)`; `mixBE l r` `(l+1,r), (l+1,r+1), (l,r)`. -/
def depths {ι : Type} : ShellIx ι → List (ℕ × ℕ)
  | .base => [(0, 0)]
  | .oneL l _ => [(l + 1, 0), (l, 0)]
  | .oneR r _ => [(0, r + 1), (0, r)]
  | .mixD l r _ => [(l + 1, r + 1), (l + 1, r)]
  | .mixBC l r _ _ => [(l + 1, r + 1), (l, r), (l, r + 1)]
  | .mixBE l r _ _ => [(l + 1, r), (l + 1, r + 1), (l, r)]

/-- The hull `[min W, max W]` of a set of sites, as an interval of `ℤ` (`[0, 0]` if empty). -/
def ivOf {L : ℕ} (W : Finset (Fin L)) : PP.Iv :=
  if h : W.Nonempty then
    ⟨((W.min' h : Fin L) : ℕ), ((W.max' h : Fin L) : ℕ), by
      exact_mod_cast Fin.le_def.mp (Finset.min'_le_max' W h)⟩
  else ⟨0, 0, le_rfl⟩

/-- **The tag of the shell `(i, t)` of the state `Y` at the run index `j`.** -/
def sinfo (P : Params) (j : ℕ) {L : ℕ} (Y : GState L) (i : Y.st.ord.idx)
    (t : ShellIx Y.st.aIdx) : SInfo L where
  clock := j
  shape := shape t
  grade := (Y.st.ord.entry i).grade
  δ := Weak.win P Y.st i
  S := QLWin.winS Y.st.part (Y.st.ord.entry i).book (QLWin.dl t) (QLWin.dr t)
  wins := (depths t).map fun p => ivOf (QLWin.winS Y.st.part (Y.st.ord.entry i).book p.1 p.2)
  ctx := Y.st.part.phys (Y.st.ord.entry i).book ∪ Finset.univ.filter fun s =>
    ∃ a : Y.st.aIdx, s ∈ Y.st.part.phys (Y.st.atom a).book ∧
      (Y.st.part.phys (Y.st.atom a).book ∩ Y.st.part.phys (Y.st.ord.entry i).book).Nonempty

/-! ## Tagged transport -/

/-- Tagged expressions for every index of a state. -/
structure TExP {L : ℕ} (Y : GState L) where
  ord : Y.st.ord.idx → TEx L
  pend : Y.st.pend.idx → TEx L
  atom : Y.st.aIdx → TEx L

/-- Drop the tags of every index. -/
def TExP.forget {L : ℕ} {Y : GState L} (e : TExP Y) : ExP Y :=
  ⟨fun i => (e.ord i).forget, fun q => (e.pend q).forget, fun a => (e.atom a).forget⟩

def TExP.start {L : ℕ} (Y : GState L) : TExP Y where
  ord := fun i => .note (ordNote Y i) (.leaf .start (Y.st.ord.entry i).op)
  pend := fun q => .note (pendNote Y q) (.leaf .start (Y.st.pend.entry q).op)
  atom := fun j => .note (atomNote Y j) (.leaf .start (Y.st.atom j).op)

section Pass
variable {L : ℕ} (P : Params) (j : ℕ) {Y : GState L} (e : TExP Y)

def tshExC (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : TEx L :=
  .shell (sinfo P j Y i t) c (shKer P Y.st i t) (.offd (e.ord i)) t.conns.length
    (fun k => e.atom (t.conns.get k))

def tshEx (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : TEx L :=
  tshExC P j e (Weak.cap P Y.st i t) i t

def tshellEx (x : Weak.AccIx P Y.st) : TEx L := tshEx P j e x.1.1 x.1.2

def tresEx (i : Y.st.ord.idx) : TEx L :=
  .res (decide (Weak.IsLong P Y.st i)) (e.ord i) (Weak.acc P Y.st i).card
    (fun k => tshEx P j e i ((Weak.acc P Y.st i).equivFin.symm k).1) Y.st.D

def tseedEx (s : Weak.Seed P Y.st) : TEx L :=
  match s.1.2 with
  | .unsel => e.ord s.1.1
  | .diag => .pinch (e.ord s.1.1)
  | .off => .offd (e.ord s.1.1)
  | .res => tresEx P j e s.1.1
  | .long => e.ord s.1.1

def twordEx (w : Weak.Word P Y.st) : TEx L :=
  .word (Weak.coef P Y.st w.2.1.1 w.1) (tseedEx P j e w.2.1.1) w.1
    (fun k => tshellEx P j e (w.2.1.2 k))

def texPassOrd : {i // i ∉ Weak.sel P Y.st} ⊕ OWord P Y.st → TEx L
  | .inl i => e.ord i.1
  | .inr w => twordEx P j e w.1

def texPassPend : (Y.st.pend.idx ⊕ NewIdx P Y.st) ⊕ ZWord P Y.st → TEx L
  | .inl (.inl q) => e.pend q
  | .inl (.inr (.inl i)) => tresEx P j e i.1
  | .inl (.inr (.inr (.inl w))) => twordEx P j e w.1
  | .inl (.inr (.inr (.inr w))) =>
      .word ((1 : ℝ) / w.1.factorial) (e.pend w.seed) w.1 (fun k => tshellEx P j e (w.shells k))
  | .inr z => .word z.coef (tresEx P j e z.seed) z.1 (fun k => tshellEx P j e (z.shells k))

def texPassAtom : Y.st.aIdx ⊕ {i // i ∈ Weak.short P Y.st} → TEx L
  | .inl a => e.atom a
  | .inr i => .pinch (e.ord i.1)

/-- **Tagged expressions through the weak pass at the run index `j`.** -/
def TExP.pass : TExP (gpassZ P Y) where
  ord := fun x => .note (ordNote (gpassZ P Y) x) (texPassOrd P j e x)
  pend := fun x => .note (pendNote (gpassZ P Y) x) (texPassPend P j e x)
  atom := fun x => .note (atomNote (gpassZ P Y) x) (texPassAtom P e x)

theorem forget_tseedEx (s : Weak.Seed P Y.st) : (tseedEx P j e s).forget = seedEx P e.forget s := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ <;> rfl

theorem forget_twordEx (w : Weak.Word P Y.st) : (twordEx P j e w).forget = wordEx P e.forget w := by
  unfold twordEx wordEx
  simp only [TEx.forget]
  rw [forget_tseedEx]
  rfl

theorem forget_pass : (e.pass P j).forget = e.forget.pass P := by
  unfold TExP.pass TExP.forget ExP.pass
  congr 1
  · funext x
    rcases x with i | w
    · rfl
    · show Ex.note _ (twordEx P j e w.1).forget = _
      rw [forget_twordEx]; rfl
  · funext x
    rcases x with ((q | i | w | w) | z)
    · rfl
    · rfl
    · show Ex.note _ (twordEx P j e w.1).forget = _
      rw [forget_twordEx]; rfl
    · rfl
    · rfl
  · funext x
    rcases x with a | i <;> rfl

end Pass

section Step
variable {L : ℕ} {Z : GState L} (e : TExP Z) (g : GData Z)

def texStepOrd : Z.st.ord.idx ⊕ g.Rel → TEx L
  | .inl i => .conj (g.Tall : Op L) (e.ord i)
  | .inr q => .conj (g.Tall : Op L) (e.pend q.1)

def texStepAtom : {j // g.asgA j = none} ⊕ g.tIdx → TEx L
  | .inl j => e.atom j.1
  | .inr τ => .leaf .table (g.toStrongData.Ftab τ)

/-- **Tagged expressions through a gated step.** -/
def TExP.step : TExP g.out where
  ord := fun x => .note (ordNote g.out x) (texStepOrd e g x)
  pend := fun q : g.Stay => .note (pendNote g.out q) (.conj (g.Tall : Op L) (e.pend q.1))
  atom := fun x => .note (atomNote g.out x) (texStepAtom e g x)

theorem forget_step : (e.step g).forget = e.forget.step g := by
  unfold TExP.step TExP.forget ExP.step
  congr 1
  · funext x
    rcases x with i | q <;> rfl
  · funext x
    rcases x with a | τ <;> rfl

end Step

section Run
variable {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
  (Y0 : GState L) (R0 : PP.Reg)

/-- **The tagged expressions of the run** (the pattern of `exW`). -/
def texW : ∀ j : ℕ, TExP (runStW P par D gate Y0 R0 j).1
  | 0 => TExP.start Y0
  | j + 1 => ((texW j).pass P j).step
      (safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2)

/-- **Dropping the tags gives `exW`.** -/
theorem forget_texW : ∀ j : ℕ, (texW P par D gate Y0 R0 j).forget = exW P par D gate Y0 R0 j
  | 0 => rfl
  | j + 1 => by
      have h1 := forget_step ((texW P par D gate Y0 R0 j).pass P j)
        (safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2)
      rw [forget_pass, forget_texW j] at h1
      exact h1

end Run

/-- The tagged expressions of the canonical run. -/
def texAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : TExP (F.runAt γ ω L j).1 :=
  texW (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j

theorem forget_texAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    (texAt F γ ω L j).forget = exAt F γ ω L j :=
  forget_texW _ _ _ _ _ _ j

/-- **The tagged root**: the actual shell `(i, t)` after `j` steps, coefficient `1`, tagged at `j`. -/
def texShellAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) : TEx L :=
  tshExC (F.Pr γ ω) j (texAt F γ ω L j) 1 i t

theorem forget_texShellAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    (texShellAt F γ ω L j i t).forget = exShellAt F γ ω L j i t := by
  unfold texShellAt exShellAt shExC tshExC
  simp only [TEx.forget]
  have h := forget_texAt F γ ω L j
  rw [← h]
  rfl

/-- **The root of `Spec.expand` for tagged terms.** -/
theorem teval_texShellAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    teval (texShellAt F γ ω L j i t) = Weak.A (F.Pr γ ω) (QPT2Cover.St F γ ω L j) i t := by
  rw [teval, forget_texShellAt, eval_exShellAt]

end QPBXT
