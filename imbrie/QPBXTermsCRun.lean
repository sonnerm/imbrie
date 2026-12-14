import imbrie.QPBXTermsC
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag

/-! # QPBXTermsCRun · the connector-exposing expressions of the run (package TERMS-C, Y6; run level)

Round QA (2026-12-08), package **TERMS-C**; design `handoff_TERMSC.md`, log `QP_TERMSC_log.md`.

* **KSPLIT** (`ksplit`): the scalar kernel of every PV shell `(i, t)` is the divided-difference
  factor `kz` times the numerators, one per connector, each linear in the connector's diagonal:
  `shKer P X i t = kz P X i t * Π_k numF (numD X i t k) (X.atom (t.conns.get k)).op`
  (`QLShell.ker`, `PV.Frame.eI/bI/cI/dI`, `QLShell.Δ_site`).
* **The transport** `texCW`/`texCAt`: the pattern of `QPBXT.texW` with values in `CEx`; every shell
  formed at the run index `j` is `shell (sinfo …) c (kz …) (offd g) n (numD …) (atoms)`, its
  connectors **exposed** (the atoms' own `CEx`). `toT_texCW`: `toT ∘ texCW = texW`, by induction
  with KSPLIT and the soundness of `exW` (`sound_exW`).
* **The root** `texShellAtC`: the actual shell `(i, t)` with exposed principal and interior
  connectors; its own outer connectors are opaque old subtrees `.tex ((texAt …).atom a)` (the
  paper's stops paid by `M_t`, CP2-B §10). `toT_texShellAtC`: `toT (texShellAtC …) = texShellAt …`.
* **Theorem A (i) at the actual shell** (`A_eq_sum_ltermsC`): for every plan,
  `Weak.A = Σ_{τ ∈ labelingsC pl (texShellAtC …)} lEvalC τ`. No hypothesis.
* `csound_texShellAtC`: every tag of the root is `WOK` (from `QPBXR1.snd_texShellAt` via `toT`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXT

namespace QPBXTC

open CEx

variable {L : ℕ}

/-! ## KSPLIT -/

section KSplit
variable (P : Params) (X : State L) (i : X.ord.idx)

/-- The window of depth `(l, r)` of the principal `i` (sites). -/
def wd (l r : ℕ) : Finset (Fin L) := QLWin.winS X.part (X.ord.entry i).book l r

/-- The reading point of the atom `j` in the context of depth `(l, r)` (`QLShell.zc`). -/
def zeta (j : X.aIdx) (l r : ℕ) : Config L → Config L := QLShell.zc X j (wd X i l r)

/-- A first difference `Δ_j (l, r) − Δ_j (l′, r′)` as a numerator datum. -/
def dPair (j : X.aIdx) (l r l' r' : ℕ) : NumD L := [(1, zeta X i j l r), (-1, zeta X i j l' r')]

/-- The mixed difference `dI_j l r` as a numerator datum. -/
def dQuad (j : X.aIdx) (l r : ℕ) : NumD L :=
  [(1, zeta X i j (l + 1) (r + 1)), (-1, zeta X i j (l + 1) r), (-1, zeta X i j l (r + 1)),
    (1, zeta X i j l r)]

/-- The numerator data of a shell index, in the order of its connectors. -/
def numDs : ShellIx X.aIdx → List (NumD L)
  | .base => []
  | .oneL l j => [dPair X i j (l + 1) 0 l 0]
  | .oneR r j => [dPair X i j 0 (r + 1) 0 r]
  | .mixD l r j => [dQuad X i j l r]
  | .mixBC l r j k => [dPair X i j l (r + 1) l r, dPair X i k (l + 1) (r + 1) l (r + 1)]
  | .mixBE l r j k => [dPair X i j l (r + 1) l r, dPair X i k (l + 1) r l r]

/-- The numerator datum of the `k`-th connector. -/
def numD (t : ShellIx X.aIdx) (k : Fin t.conns.length) : NumD L := (numDs X i t).getD k.val []

/-- **The divided-difference factor** of the kernel (the gaps read every atom; data). -/
def kz : ShellIx X.aIdx → Config L → Config L → ℝ
  | .base => fun u v => Weak.fd P X i
      ((Weak.frame X i).gap 0 0 (Transfer.enc X.part u) (Transfer.enc X.part v))
  | .oneL l _ => fun u v => ImbrieModel.RecordStage.first (Weak.fd P X i)
      ((Weak.frame X i).gap (l + 1) 0 (Transfer.enc X.part u) (Transfer.enc X.part v))
      ((Weak.frame X i).gap l 0 (Transfer.enc X.part u) (Transfer.enc X.part v))
  | .oneR r _ => fun u v => ImbrieModel.RecordStage.first (Weak.fd P X i)
      ((Weak.frame X i).gap 0 (r + 1) (Transfer.enc X.part u) (Transfer.enc X.part v))
      ((Weak.frame X i).gap 0 r (Transfer.enc X.part u) (Transfer.enc X.part v))
  | .mixD l r _ => fun u v => ImbrieModel.RecordStage.first (Weak.fd P X i)
      ((Weak.frame X i).gap (l + 1) (r + 1) (Transfer.enc X.part u) (Transfer.enc X.part v))
      ((Weak.frame X i).gap (l + 1) r (Transfer.enc X.part u) (Transfer.enc X.part v))
  | .mixBC l r _ _ => fun u v => ImbrieModel.RecordStage.second (Weak.fd P X i)
      ((Weak.frame X i).gap (l + 1) (r + 1) (Transfer.enc X.part u) (Transfer.enc X.part v))
      ((Weak.frame X i).gap l r (Transfer.enc X.part u) (Transfer.enc X.part v))
      ((Weak.frame X i).gap l (r + 1) (Transfer.enc X.part u) (Transfer.enc X.part v))
  | .mixBE l r _ _ => fun u v => ImbrieModel.RecordStage.second (Weak.fd P X i)
      ((Weak.frame X i).gap (l + 1) r (Transfer.enc X.part u) (Transfer.enc X.part v))
      ((Weak.frame X i).gap (l + 1) (r + 1) (Transfer.enc X.part u) (Transfer.enc X.part v))
      ((Weak.frame X i).gap l r (Transfer.enc X.part u) (Transfer.enc X.part v))

/-- `Δ_j` at the windows of the principal, in sites. -/
theorem Δ_wd (j : X.aIdx) (l r : ℕ) (u v : Config L) :
    (Weak.frame X i).Δ j l r (Transfer.enc X.part u) (Transfer.enc X.part v) =
      ((X.atom j).op (zeta X i j l r u) (zeta X i j l r u)).re -
        ((X.atom j).op (zeta X i j l r v) (zeta X i j l r v)).re :=
  QLShell.Δ_site X _ j l r u v

theorem numV_dPair (j : X.aIdx) (l r l' r' : ℕ) (u v : Config L) :
    numV (dPair X i j l r l' r') (X.atom j).op u v =
      (Weak.frame X i).Δ j l r (Transfer.enc X.part u) (Transfer.enc X.part v) -
        (Weak.frame X i).Δ j l' r' (Transfer.enc X.part u) (Transfer.enc X.part v) := by
  rw [Δ_wd, Δ_wd]
  simp only [numV, dPair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem numV_dQuad (j : X.aIdx) (l r : ℕ) (u v : Config L) :
    numV (dQuad X i j l r) (X.atom j).op u v =
      (Weak.frame X i).dI j l r (Transfer.enc X.part u) (Transfer.enc X.part v) := by
  simp only [PV.Frame.dI, Δ_wd]
  simp only [numV, dQuad, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The product of the numerators of a shell index. -/
def numProd (t : ShellIx X.aIdx) : Config L → Config L → ℝ :=
  ∏ k : Fin t.conns.length, numF (numD X i t k) (X.atom (t.conns.get k)).op

theorem numProd_base : numProd X i .base = 1 := Fin.prod_univ_zero _

theorem numProd_oneL (l : ℕ) (j : X.aIdx) :
    numProd X i (.oneL l j) = numF (dPair X i j (l + 1) 0 l 0) (X.atom j).op :=
  Fin.prod_univ_one _

theorem numProd_oneR (r : ℕ) (j : X.aIdx) :
    numProd X i (.oneR r j) = numF (dPair X i j 0 (r + 1) 0 r) (X.atom j).op :=
  Fin.prod_univ_one _

theorem numProd_mixD (l r : ℕ) (j : X.aIdx) :
    numProd X i (.mixD l r j) = numF (dQuad X i j l r) (X.atom j).op :=
  Fin.prod_univ_one _

theorem numProd_mixBC (l r : ℕ) (j k : X.aIdx) :
    numProd X i (.mixBC l r j k) = numF (dPair X i j l (r + 1) l r) (X.atom j).op *
      numF (dPair X i k (l + 1) (r + 1) l (r + 1)) (X.atom k).op :=
  Fin.prod_univ_two _

theorem numProd_mixBE (l r : ℕ) (j k : X.aIdx) :
    numProd X i (.mixBE l r j k) = numF (dPair X i j l (r + 1) l r) (X.atom j).op *
      numF (dPair X i k (l + 1) r l r) (X.atom k).op :=
  Fin.prod_univ_two _

/-- **KSPLIT**: the shell kernel is the divided-difference factor times one numerator per
connector, each linear in the connector's operator. -/
theorem ksplit (t : ShellIx X.aIdx) :
    shKer P X i t = kz P X i t *
      ∏ k : Fin t.conns.length, numF (numD X i t k) (X.atom (t.conns.get k)).op := by
  show shKer P X i t = kz P X i t * numProd X i t
  funext u v
  cases t with
  | base =>
      rw [numProd_base]
      simp [shKer, QLShell.ker, kz]
  | oneL l j =>
      have h := numV_dPair X i j (l + 1) 0 l 0 u v
      rw [numProd_oneL]
      simp only [Pi.mul_apply, shKer, QLShell.ker, kz, PV.Frame.eI, numF, h]
      ring
  | oneR r j =>
      have h := numV_dPair X i j 0 (r + 1) 0 r u v
      rw [numProd_oneR]
      simp only [Pi.mul_apply, shKer, QLShell.ker, kz, PV.Frame.bI, numF, h]
      ring
  | mixD l r j =>
      have h := numV_dQuad X i j l r u v
      rw [numProd_mixD]
      simp only [Pi.mul_apply, shKer, QLShell.ker, kz, numF, h]
      ring
  | mixBC l r j k =>
      have h1 := numV_dPair X i j l (r + 1) l r u v
      have h2 := numV_dPair X i k (l + 1) (r + 1) l (r + 1) u v
      rw [numProd_mixBC]
      simp only [shKer, QLShell.ker, kz, PV.Frame.bI, PV.Frame.cI, PV.Frame.eI, Pi.mul_apply,
        numF, h1, h2]
      ring
  | mixBE l r j k =>
      have h1 := numV_dPair X i j l (r + 1) l r u v
      have h2 := numV_dPair X i k (l + 1) r l r u v
      rw [numProd_mixBE]
      simp only [shKer, QLShell.ker, kz, PV.Frame.bI, PV.Frame.eI, Pi.mul_apply, numF, h1, h2]
      ring

end KSplit

/-! ## The transport along the run -/

/-- Connector-exposing expressions for every index of a state. -/
structure CExP (Y : GState L) where
  ord : Y.st.ord.idx → CEx L
  pend : Y.st.pend.idx → CEx L
  atom : Y.st.aIdx → CEx L

/-- The old expressions of every index. -/
def CExP.toT {Y : GState L} (e : CExP Y) : TExP Y :=
  ⟨fun i => CEx.toT (e.ord i), fun q => CEx.toT (e.pend q), fun a => CEx.toT (e.atom a)⟩

def CExP.start (Y : GState L) : CExP Y where
  ord := fun i => .note (ordNote Y i) (.leaf .start (Y.st.ord.entry i).op)
  pend := fun q => .note (pendNote Y q) (.leaf .start (Y.st.pend.entry q).op)
  atom := fun j => .note (atomNote Y j) (.leaf .start (Y.st.atom j).op)

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} (e : CExP Y)

/-- The shell `(i, t)` with coefficient `c`, its connectors exposed. -/
def cshExC (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : CEx L :=
  .shell (sinfo P j Y i t) c (kz P Y.st i t) (.offd (e.ord i)) t.conns.length (numD Y.st i t)
    (fun k => e.atom (t.conns.get k))

def cshEx (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : CEx L :=
  cshExC P j e (Weak.cap P Y.st i t) i t

def cshellEx (x : Weak.AccIx P Y.st) : CEx L := cshEx P j e x.1.1 x.1.2

def cresEx (i : Y.st.ord.idx) : CEx L :=
  .res (decide (Weak.IsLong P Y.st i)) (e.ord i) (Weak.acc P Y.st i).card
    (fun k => cshEx P j e i ((Weak.acc P Y.st i).equivFin.symm k).1) Y.st.D

def cseedEx (s : Weak.Seed P Y.st) : CEx L :=
  match s.1.2 with
  | .unsel => e.ord s.1.1
  | .diag => .pinch (e.ord s.1.1)
  | .off => .offd (e.ord s.1.1)
  | .res => cresEx P j e s.1.1
  | .long => e.ord s.1.1

def cwordEx (w : Weak.Word P Y.st) : CEx L :=
  .word (Weak.coef P Y.st w.2.1.1 w.1) (cseedEx P j e w.2.1.1) w.1
    (fun k => cshellEx P j e (w.2.1.2 k))

def cexPassOrd : {i // i ∉ Weak.sel P Y.st} ⊕ OWord P Y.st → CEx L
  | .inl i => e.ord i.1
  | .inr w => cwordEx P j e w.1

def cexPassPend : (Y.st.pend.idx ⊕ NewIdx P Y.st) ⊕ ZWord P Y.st → CEx L
  | .inl (.inl q) => e.pend q
  | .inl (.inr (.inl i)) => cresEx P j e i.1
  | .inl (.inr (.inr (.inl w))) => cwordEx P j e w.1
  | .inl (.inr (.inr (.inr w))) =>
      .word ((1 : ℝ) / w.1.factorial) (e.pend w.seed) w.1 (fun k => cshellEx P j e (w.shells k))
  | .inr z => .word z.coef (cresEx P j e z.seed) z.1 (fun k => cshellEx P j e (z.shells k))

def cexPassAtom : Y.st.aIdx ⊕ {i // i ∈ Weak.short P Y.st} → CEx L
  | .inl a => e.atom a
  | .inr i => .pinch (e.ord i.1)

/-- **Connector-exposing expressions through the weak pass at the run index `j`.** -/
def CExP.pass : CExP (gpassZ P Y) where
  ord := fun x => .note (ordNote (gpassZ P Y) x) (cexPassOrd P j e x)
  pend := fun x => .note (pendNote (gpassZ P Y) x) (cexPassPend P j e x)
  atom := fun x => .note (atomNote (gpassZ P Y) x) (cexPassAtom P e x)

variable {P j e}

/-- The atoms of a ledger evaluate to the stored operators. -/
def AtomSound (e : CExP Y) : Prop := ∀ a, ceval (e.atom a) = (Y.st.atom a).op

theorem toT_cshExC (hA : AtomSound e) (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    CEx.toT (cshExC P j e c i t) = tshExC P j e.toT c i t := by
  have hk : kz P Y.st i t * ∏ k : Fin t.conns.length,
      numF (numD Y.st i t k) (TEx.teval (CEx.toT (e.atom (t.conns.get k)))) = shKer P Y.st i t := by
    rw [ksplit]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← ceval_eq_teval, hA]
  show TEx.shell _ _ (kz P Y.st i t * ∏ k : Fin t.conns.length,
      numF (numD Y.st i t k) (TEx.teval (CEx.toT (e.atom (t.conns.get k))))) _ _ _ = _
  rw [hk]
  rfl

theorem toT_cshEx (hA : AtomSound e) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    CEx.toT (cshEx P j e i t) = tshEx P j e.toT i t :=
  toT_cshExC hA _ i t

theorem toT_cshellEx (hA : AtomSound e) (x : Weak.AccIx P Y.st) :
    CEx.toT (cshellEx P j e x) = tshellEx P j e.toT x :=
  toT_cshEx hA _ _

theorem toT_cresEx (hA : AtomSound e) (i : Y.st.ord.idx) :
    CEx.toT (cresEx P j e i) = tresEx P j e.toT i := by
  unfold cresEx tresEx
  simp only [CEx.toT]
  congr 1
  funext k
  exact toT_cshEx hA _ _

theorem toT_cseedEx (hA : AtomSound e) (s : Weak.Seed P Y.st) :
    CEx.toT (cseedEx P j e s) = tseedEx P j e.toT s := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · rfl
  · rfl
  · rfl
  · exact toT_cresEx hA i
  · rfl

theorem toT_cwordEx (hA : AtomSound e) (w : Weak.Word P Y.st) :
    CEx.toT (cwordEx P j e w) = twordEx P j e.toT w := by
  unfold cwordEx twordEx
  simp only [CEx.toT]
  rw [toT_cseedEx hA]
  congr 1
  funext k
  exact toT_cshellEx hA _

theorem toT_pass (hA : AtomSound e) : (e.pass P j).toT = e.toT.pass P j := by
  unfold CExP.pass CExP.toT TExP.pass
  congr 1
  · funext x
    rcases x with i | w
    · rfl
    · show TEx.note _ (CEx.toT (cwordEx P j e w.1)) = _
      rw [toT_cwordEx hA]; rfl
  · funext x
    rcases x with ((q | i | w | w) | z)
    · rfl
    · show TEx.note _ (CEx.toT (cresEx P j e i.1)) = _
      rw [toT_cresEx hA]; rfl
    · show TEx.note _ (CEx.toT (cwordEx P j e w.1)) = _
      rw [toT_cwordEx hA]; rfl
    · show TEx.note _ (TEx.word _ (CEx.toT (e.pend w.seed)) w.1
          (fun k => CEx.toT (cshellEx P j e (w.shells k)))) = _
      simp only [toT_cshellEx hA]
      rfl
    · show TEx.note _ (TEx.word _ (CEx.toT (cresEx P j e z.seed)) z.1
          (fun k => CEx.toT (cshellEx P j e (z.shells k)))) = _
      simp only [toT_cshellEx hA, toT_cresEx hA]
      rfl
  · funext x
    rcases x with a | i <;> rfl

end Pass

section Step
variable {Z : GState L} (e : CExP Z) (g : GData Z)

def cexStepOrd : Z.st.ord.idx ⊕ g.Rel → CEx L
  | .inl i => .conj (g.Tall : Op L) (e.ord i)
  | .inr q => .conj (g.Tall : Op L) (e.pend q.1)

def cexStepAtom : {j // g.asgA j = none} ⊕ g.tIdx → CEx L
  | .inl j => e.atom j.1
  | .inr τ => .leaf .table (g.toStrongData.Ftab τ)

/-- **Connector-exposing expressions through a gated step.** -/
def CExP.step : CExP g.out where
  ord := fun x => .note (ordNote g.out x) (cexStepOrd e g x)
  pend := fun q : g.Stay => .note (pendNote g.out q) (.conj (g.Tall : Op L) (e.pend q.1))
  atom := fun x => .note (atomNote g.out x) (cexStepAtom e g x)

theorem toT_step : (e.step g).toT = e.toT.step g := by
  unfold CExP.step CExP.toT TExP.step
  congr 1
  · funext x
    rcases x with i | q <;> rfl
  · funext x
    rcases x with a | τ <;> rfl

end Step

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
  (Y0 : GState L) (R0 : PP.Reg)

/-- **The connector-exposing expressions of the run** (the pattern of `texW`). -/
def texCW : ∀ j : ℕ, CExP (runStW P par D gate Y0 R0 j).1
  | 0 => CExP.start Y0
  | j + 1 => ((texCW j).pass P j).step
      (safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2)

/-- **`toT ∘ texCW = texW`** (KSPLIT and the soundness of `exW`). -/
theorem toT_texCW : ∀ j : ℕ, (texCW P par D gate Y0 R0 j).toT = texW P par D gate Y0 R0 j
  | 0 => rfl
  | j + 1 => by
      have ih := toT_texCW j
      have hA : AtomSound (texCW P par D gate Y0 R0 j) := by
        intro a
        rw [ceval_eq_teval]
        have h1 : CEx.toT ((texCW P par D gate Y0 R0 j).atom a) =
            (texW P par D gate Y0 R0 j).atom a := by
          rw [← ih]; rfl
        rw [h1]
        have h2 : ((texW P par D gate Y0 R0 j).atom a).forget = (exW P par D gate Y0 R0 j).atom a := by
          rw [← forget_texW]; rfl
        rw [TEx.teval, h2]
        exact (sound_exW P par D gate Y0 R0 j).atom a
      show (((texCW P par D gate Y0 R0 j).pass P j).step _).toT = _
      rw [toT_step, toT_pass hA, ih]
      rfl

/-- The atoms of the transport evaluate to the stored operators. -/
theorem atomSound_texCW (j : ℕ) : AtomSound (texCW P par D gate Y0 R0 j) := by
  intro a
  rw [ceval_eq_teval]
  have h1 : CEx.toT ((texCW P par D gate Y0 R0 j).atom a) = (texW P par D gate Y0 R0 j).atom a := by
    rw [← toT_texCW]; rfl
  rw [h1]
  have h2 : ((texW P par D gate Y0 R0 j).atom a).forget = (exW P par D gate Y0 R0 j).atom a := by
    rw [← forget_texW]; rfl
  rw [TEx.teval, h2]
  exact (sound_exW P par D gate Y0 R0 j).atom a

end Run

/-- The connector-exposing expressions of the canonical run. -/
def texCAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : CExP (F.runAt γ ω L j).1 :=
  texCW (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j

theorem toT_texCAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    (texCAt F γ ω L j).toT = texAt F γ ω L j :=
  toT_texCW _ _ _ _ _ _ j

/-! ## The root -/

/-- The root shell over a ledger: principal and interior connectors exposed (`e`), the shell's own
connectors opaque old subtrees (`eT`). -/
def rootC (P : Params) (j : ℕ) {Y : GState L} (e : CExP Y) (eT : TExP Y) (c : ℝ)
    (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : CEx L :=
  .shell (sinfo P j Y i t) c (kz P Y.st i t) (.offd (e.ord i)) t.conns.length (numD Y.st i t)
    (fun k => .tex (eT.atom (t.conns.get k)))

/-- **The connector-exposing root**: the actual shell `(i, t)` after `j` steps, coefficient `1`. -/
def texShellAtC (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) : CEx L :=
  rootC (F.Pr γ ω) j (texCAt F γ ω L j) (texAt F γ ω L j) 1 i t

/-- **The root's old expression is the old root.** -/
theorem toT_texShellAtC (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    CEx.toT (texShellAtC F γ ω L j i t) = texShellAt F γ ω L j i t := by
  have hk : kz (F.Pr γ ω) (QPT2Cover.St F γ ω L j) i t * ∏ k : Fin t.conns.length,
      numF (numD (QPT2Cover.St F γ ω L j) i t k)
        (TEx.teval (CEx.toT (CEx.tex ((texAt F γ ω L j).atom (t.conns.get k))))) =
      shKer (F.Pr γ ω) (QPT2Cover.St F γ ω L j) i t := by
    rw [ksplit]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    have h2 : ((texAt F γ ω L j).atom (t.conns.get k)).forget =
        (exAt F γ ω L j).atom (t.conns.get k) := by
      rw [← forget_texAt]; rfl
    show numF _ (TEx.teval ((texAt F γ ω L j).atom (t.conns.get k))) = _
    rw [TEx.teval, h2, eval_exAt_atom]
  have hp : CEx.toT ((texCAt F γ ω L j).ord i) = (texAt F γ ω L j).ord i := by
    rw [← toT_texCAt]; rfl
  show TEx.shell _ _ _ (TEx.offd (CEx.toT ((texCAt F γ ω L j).ord i))) _ _ = _
  rw [hk, hp]
  rfl

/-- **Theorem A (i) at the actual shell, connectors exposed**: for every plan, the labeled terms of
the connector-exposing root sum to `Weak.A`. -/
theorem A_eq_sum_ltermsC (pl : PlanC L) (F : RuleFam) (γ : ℝ) (ω : Disorder) (j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    Weak.A (F.Pr γ ω) (QPT2Cover.St F γ ω L j) i t =
      ((labelingsC pl (texShellAtC F γ ω L j i t)).map CLEx.lEvalC).sum := by
  rw [← ceval_eq_sum_labelingsC, ceval_eq_teval, toT_texShellAtC, teval_texShellAt]

/-- **Every tag of the root is `WOK`.** -/
theorem csound_texShellAtC (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    CSound (texShellAtC F γ ω L j i t) := by
  apply csound_of_tsound
  rw [toT_texShellAtC]
  exact QPBXR1.snd_texShellAt F γ ω L j i t

/-- **Every labeled term of the root under the canonical plan is sound** (so its shadow is `LOK`). -/
theorem clok_labelingsC_root (cut : Note L → Bool) (F : RuleFam) (γ : ℝ) (ω : Disorder) (j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t), CLOK τ :=
  labelingsC_clok cut _ (csound_texShellAtC F γ ω L j i t)

end QPBXTC
