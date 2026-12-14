import imbrie.QRCLEdge
import imbrie.QRCSEdge

/-! # QRCLPCompA · `CompPrimFlipS`, the `A` half (work order W1, 5b)

`shellS P cs X i t = Σ_y wt(y) • Weak.A P {X with plus := y} i t`, and each `Weak.A` is
`antisym (pull (ShellIx.pv frame f (lift goff)))` with `pv` an entrywise (`ofScalar`) kernel built from the
atom values at the plus evaluations `ev` of the frame. The plus label `y` enters only inside `ev`, and the
atom values are `Re d.op w w` for a diagonal entry read at a configuration `w` that is the same for `u` and
`fz u`, or `fz` of it: so every kernel is invariant, termwise in `y`. No weight is read at `z`.

Result: `QRCLPCompA.compPrimFlipSA`, needing only `FlipSt z X` (the extra hypotheses `SInv`, `HermSt`,
`FreeAt`, the core condition are not used). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCLPCompA

open MBL PX QRCS QRCL PX.RS

variable {L : ℕ}

/-- A read: `u` on `c`, `a` elsewhere. -/
def rd (c : Fin L → Prop) (a u : Config L) : Config L := fun i => if c i then u i else a i

/-- If the read takes `u` at `z` it flips with `u`, else it does not see `u` at `z`. -/
theorem read_flip (z : Fin L) (c : Fin L → Prop) (a u : Config L) :
    rd c a (fz z u) = rd c a u ∨ rd c a (fz z u) = fz z (rd c a u) := by
  by_cases hz : c z
  · right
    funext i
    by_cases hi : i = z
    · subst hi; simp [rd, hz, fz]
    · simp [rd, fz_ne z _ hi]
  · left
    funext i
    by_cases hi : i = z
    · subst hi; simp [rd, hz]
    · by_cases hc : c i <;> simp [rd, hc, fz_ne z _ hi]

/-- The read configuration of an atom value at the plus evaluation of `enc u`. -/
theorem dec_read (P : Partition L) (d : Atom L P.n) (S : Finset (Fin P.n)) (y u : Config L) :
    Transfer.dec P (PV.splice d.book (PV.splice S (Transfer.enc P u) fun _ => y) fun _ => 0) =
      rd (fun i => P.cellOf i ∈ d.book ∧ P.cellOf i ∈ S)
        (fun i => if P.cellOf i ∈ d.book then y i else 0) u := by
  funext i
  by_cases h1 : P.cellOf i ∈ d.book <;> by_cases h2 : P.cellOf i ∈ S <;>
    simp [rd, Transfer.dec, PV.splice, Transfer.enc, P.mem_cellOf i, h1, h2]

/-- **An atom value at a plus evaluation does not see the flip of `u` at `z`.** -/
theorem atomOf_val_flip (z : Fin L) (P : Partition L) (d : Atom L P.n) (hd : QRCS.FlipInv z d.op)
    (S : Finset (Fin P.n)) (y u : Config L) :
    (Transfer.atomOf P d).val (PV.splice S (Transfer.enc P (fz z u)) fun _ => y) =
      (Transfer.atomOf P d).val (PV.splice S (Transfer.enc P u) fun _ => y) := by
  show (d.op _ _).re = (d.op _ _).re
  rw [dec_read, dec_read]
  rcases read_flip z (fun i => P.cellOf i ∈ d.book ∧ P.cellOf i ∈ S)
    (fun i => if P.cellOf i ∈ d.book then y i else 0) u with h | h
  · rw [h]
  · rw [h, hd]

/-- **Every PV shell kernel is invariant** once the atom values at plus evaluations are. -/
theorem pull_pv_flip (z : Fin L) (P : Partition L) {ι : Type} [Fintype ι]
    (F : PV.Frame P.n (Config L) ι)
    (hF : ∀ j S u, (F.atom j).val (F.ev S (Transfer.enc P (fz z u))) =
      (F.atom j).val (F.ev S (Transfer.enc P u)))
    (f : ℝ → ℝ) {W : Op L} (hW : QRCS.FlipInv z W) (t : ShellIx ι) :
    QRCS.FlipInv z (Transfer.pull P (ShellIx.pv F f (Transfer.lift P W) t)) := by
  have hΔ : ∀ j l r u v, F.Δ j l r (Transfer.enc P (fz z u)) (Transfer.enc P (fz z v)) =
      F.Δ j l r (Transfer.enc P u) (Transfer.enc P v) := by
    intro j l r u v
    simp only [PV.Frame.Δ, hF]
  have hg : ∀ l r u v, F.gap l r (Transfer.enc P (fz z u)) (Transfer.enc P (fz z v)) =
      F.gap l r (Transfer.enc P u) (Transfer.enc P v) := by
    intro l r u v
    simp only [PV.Frame.gap, hΔ]
  have hb : ∀ j l r u v, F.bI j l r (Transfer.enc P (fz z u)) (Transfer.enc P (fz z v)) =
      F.bI j l r (Transfer.enc P u) (Transfer.enc P v) := by
    intro j l r u v
    simp only [PV.Frame.bI, hΔ]
  have he : ∀ j l r u v, F.eI j l r (Transfer.enc P (fz z u)) (Transfer.enc P (fz z v)) =
      F.eI j l r (Transfer.enc P u) (Transfer.enc P v) := by
    intro j l r u v
    simp only [PV.Frame.eI, hΔ]
  have hc : ∀ j l r u v, F.cI j l r (Transfer.enc P (fz z u)) (Transfer.enc P (fz z v)) =
      F.cI j l r (Transfer.enc P u) (Transfer.enc P v) := by
    intro j l r u v
    simp only [PV.Frame.cI, he]
  have hd : ∀ j l r u v, F.dI j l r (Transfer.enc P (fz z u)) (Transfer.enc P (fz z v)) =
      F.dI j l r (Transfer.enc P u) (Transfer.enc P v) := by
    intro j l r u v
    simp only [PV.Frame.dI, hΔ]
  intro u v
  cases t <;>
  simp [ShellIx.pv, PV.Frame.base, PV.Frame.phi, PV.Frame.oneL, PV.Frame.oneR, PV.Frame.mixD,
    PV.Frame.mixBC, PV.Frame.mixBE, Transfer.pull_ofScalar_lift, hg, hb, he, hc, hd, hW u v]

/-- **`Weak.A` is flip-invariant** (any state with flip-invariant atoms and records). -/
theorem weakA_flip {z : Fin L} {X : PX.State L} (hX : FlipSt z X) (P : PX.Params) (i : X.ord.idx)
    (t : ShellIx X.aIdx) : QRCS.FlipInv z (Weak.A P X i t) := by
  unfold Weak.A
  apply QRCS.flipInv_antisym
  have hW : QRCS.FlipInv z (Weak.goff X i) :=
    QRCS.flipInv_sub (hX.ord i) (QRCS.flipInv_pinch (hX.ord i))
  refine pull_pv_flip z X.part _ ?_ _ hW t
  intro j S u
  exact atomOf_val_flip z X.part (X.atom j) (hX.atom j) S X.plus u

/-- **The shells of Definition S are flip-invariant** (termwise in the plus label `y`). -/
theorem shellS_flip {z : Fin L} {X : PX.State L} (hX : FlipSt z X) (P : PX.Params)
    (cs : I1WPrim.Units L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    QRCS.FlipInv z (I1WPrim.shellS P cs X i t) := by
  unfold I1WPrim.shellS
  refine QRCS.flipInv_sum _ _ fun y _ => QRCS.flipInv_smul _ ?_
  exact weakA_flip (X := { X with plus := y }) ⟨hX.atom, hX.ord, hX.pend, hX.gate, hX.U⟩ P i t

/-- **The `A` half of `CompPrimFlipS`, exactly as frozen.** -/
def CompPrimFlipSA : Prop :=
  ∀ (par' : I1FRun.Params) (P : PX.Params) (L : ℕ) (Fr : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (X : PX.State L)
    (z : Fin L), I1MPass.SInv X → I1WHerm.HermSt X → FlipSt z X → FreeAt z X →
      (∀ c ∈ Fr.cores, z ∉ clip L c.iv) → ∀ i t, QRCS.FlipInv z ((I1WTRun.compPrimT par' P Fr gt X).A i t)

theorem compPrimFlipSA : CompPrimFlipSA := fun _ P _ Fr gt _ _ _ _ hX _ _ i t =>
  shellS_flip hX P (I1WPrim.coreUnits Fr gt) i t

end QRCLPCompA
