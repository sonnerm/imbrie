import imbrie.QULfAsm
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULfLoc · the completed side of `QPLR.CClock` on the LOCAL run (worker QULf; log `QU_LF_log.md` §6)

The local run of a Type I row is `runT … (wL e ω) (maskL e r) (decH r.1)`: local sample, local mask
(hard off `Q`), local history (the records of `H` whose guard meets `Q`, clock `≤ j`). Upstream's state
invariants along `wRunC` (DT's `DTInvC`, GF's roster and supports) are proved for an `I1Geom.Adm` (resp.
`AdmC`) history from the canonical start at the RULE's mask. The local history is not admissible in
general (`QU_EX_log`, `QU_GSEP_log` F1) and `maskL e r` is not the local sample's own mask
(`QU_DR_log` D1), so none of them applies; they stay hypotheses here, in the form the witness's run
discharges (`QULfRun.StInv` and `MetaInv`).

And one more input is NOT a one-side invariant: the gates of the local births whose box lies in `Q`
(`GateInQ`). On the witness's run they are one by the birth tests (`BirthTestsIn`). On the local run
they are computed on the local state; they are one when the two completed passes agree inside the
birth's guard at the birth's clock (GLOC's `BirthLoc`, then `GapOK` transfers: the gaps read the birth
block and `r_{Q_β}`, `Q_β ⊆ Q`). That is the two-run comparison at EARLIER clocks: the local side's
`CClock` at clock `k` needs the comparison of the two runs at the clocks `< k`. So `T1Runs.l` cannot be
discharged as a standalone hypothesis of the local run; it needs a joint strong induction with `iv`,
`mid` (log §6).

* `MetaInv`: `P2`, `BB`, graded finiteness, atom supports of a state;
* **`cclockC_of_inv`**: `CClockC` at clock `k` of ANY completed run from the empty register along a
  clock-sorted history, from `StInv`, `MetaInv`, the cores of gate below one off `Kg k`, `Km k ⊆ Kg k ⊆ K k`
  and the reach `AllClos (Km k) (Kg k)`;
* `GateInQ`, **`gated_miss_loc`**: on the local run, given `GateInQ`, every core of gate below one misses
  `Kg k` (gate margin on `Kg`); **`cclockC_runL`**: `CClockC` at every clock of the local run from
  `StInv`, `MetaInv` of the local states, `GateInQ`, the box families and the reach. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULfLoc

open ImbrieModel PX PX.PW PX.RS PX.RP I1OpRun I1WRun PX.FC QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-- **The metadata and support invariants of a state read by `nearC`, `val`, `interC`.** -/
structure MetaInv (Y : GState L) : Prop where
  p2 : PW.P2 Y
  bb : QULfVal.BB Y
  gf : Y.st.GradedFinite
  asup : ∀ a, MFI.SupportedOn (Y.st.part.phys (Y.st.atom a).book) (Y.st.atom a).op

/-- **The completed side of `QPLR.CClock` at clock `k` of any completed run** from the empty register
along a clock-sorted history, from a start at PX clock `1`: the state invariants (`StInv`, `MetaInv`),
the cores of gate below one off `Kg k`, `Km k ⊆ Kg k ⊆ K k`, and the reach `AllClos (Km k) (Kg k)`. -/
theorem cclockC_of_inv (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (H : I1Hist.Hist) (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k))
    {K Kg Km : ℕ → Finset (Fin L)} (k : ℕ) (hmg : Km k ⊆ Kg k) (hgK : Kg k ⊆ K k)
    (hst : QULfRun.StInv (wRunC par W D ω o Y0 I1Geom.reg0 H k))
    (hmeta : MetaInv (wRunC par W D ω o Y0 I1Geom.reg0 H k).Y)
    (hmiss : ∀ c ∈ I1WPrim.coreUnits (L := L) (wRunC par W D ω o Y0 I1Geom.reg0 H k).F
      (wRunC par W D ω o Y0 I1Geom.reg0 H k).gt, c.2 ≠ 1 → Disjoint c.1 (Kg k))
    (hcl : QLShell.AllClos (Km k) (Kg k) (wRunC par W D ω o Y0 I1Geom.reg0 H k).Y) :
    QULfAsm.CClockC par W D ω o Y0 I1Geom.reg0 H K Km k :=
  have hclK := QULfAsm.allClos_mono hcl hgK
  ⟨QULfRun.lg_of_stInv par W hst hmg hmiss hcl,
    QULfVal.nearOK_of hmeta.gf hst.book hmeta.bb hclK,
    ⟨hst.osup, hmeta.asup, hclK,
      QULfVal.rq_of_part _ (QULfVal.part_eq par W D ω o Y0 I1Geom.reg0 H hk hs k)⟩,
    QULfVal.interC_of par W hst.book hmeta.p2 hmeta.bb⟩

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- The local run of a Type I row. -/
abbrev runLoc (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) : ℕ → WSt L :=
  runT F par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1)

/-- **The local births whose box lies in `Q` have gate one on the local run** (the local analogue
of `BirthTestsIn`; NOT a one-side invariant: it follows from the two-run comparison at the birth's
clock, log §6). -/
def GateInQ (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) : Prop :=
  ∀ k', ∀ q ∈ birthsAt (decH r.1) k',
    (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L
      (wPassC par' (WT F par' γ (QPLR.wL e ω)) (runLoc F par' γ L e r ω k')).st.k q.2.2).sites ⊆
        resBox e →
    (birthGate (WT F par' γ (QPLR.wL e ω)) (QPLR.wL e ω) 0
      (wPassC par' (WT F par' γ (QPLR.wL e ω)) (runLoc F par' γ L e r ω k')) q).1 = 1

/-- On the local run, a stored gate below one comes from a local birth whose box leaves `Q`
(given `GateInQ`). -/
theorem gated_leaves_loc (hin : GateInQ F par' γ L e r ω) (k : ℕ) (B : PP.Iv)
    (hB : ((runLoc F par' γ L e r ω k).gt B).1 ≠ 1) :
    ∃ k' < k, ∃ q ∈ birthsAt (decH r.1) k', q.2.1 = B ∧
      ¬ (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L
        (wPassC par' (WT F par' γ (QPLR.wL e ω)) (runLoc F par' γ L e r ω k')).st.k q.2.2).sites ⊆
          resBox e :=
  QULfGate.gated_leaves_gen par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _ I1Geom.reg0
    (decH r.1) (resBox e) hin k B hB

/-- The box of a local birth of history clock `k'` has radius `boxRad k'`. -/
theorem boxS_runLoc (k' : ℕ) (S : PP.Iv) :
    boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L
      (wPassC par' (WT F par' γ (QPLR.wL e ω)) (runLoc F par' γ L e r ω k')).st.k S =
      boxOf 0 L S (QULfGate.boxRad F γ k') := by
  have hk : (wPassC par' (WT F par' γ (QPLR.wL e ω)) (runLoc F par' γ L e r ω k')).st.k = k' + 1 := by
    have h := QPLR.wRunC_clock par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k'
    have h1 : (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L
      (F.plus L)).st.k = 1 := rfl
    show (wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k').Y.st.k = k' + 1
    rw [h, h1]
    omega
  rw [hk]
  rfl

/-- **On the local run, every core of gate below one misses `Kg k`**, given `GateInQ`, for a decreasing
family `Kg` with the gate margin (the local records are records of the witness's admissible history:
`B ⊆ S` and the (A5) guard bound). -/
theorem gated_miss_loc (hW : RowWit F par' γ L e r ω H μ j) (hin : GateInQ F par' γ L e r ω)
    {Kg : ℕ → Finset (Fin L)} (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hm : QULfGate.GateMarginF F γ L e Kg)
    (k : ℕ) :
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runLoc F par' γ L e r ω k).F (runLoc F par' γ L e r ω k).gt,
      c.2 ≠ 1 → Disjoint c.1 (Kg k) := by
  intro c hc hne
  obtain ⟨Pc, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨k', hk', q, hq, hqB, hbox⟩ := gated_leaves_loc hin k Pc.iv hne
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ).1
  have hBS : β.B.Sub β.S := (hW.2.1.recs β hβH).BS
  have hlen : β.S.len ≤ QUGSep.gk F.par β.k := QUGSep.glen_wit hW hβH
  have hanti : Kg k ⊆ Kg (k' + 1) := by
    have : ∀ n, Kg (k' + 1 + n) ⊆ Kg (k' + 1) := by
      intro n
      induction n with
      | zero => exact Finset.Subset.refl _
      | succ n ih => exact (hg1 _).trans ih
    have e := this (k - (k' + 1))
    rwa [show k' + 1 + (k - (k' + 1)) = k by omega] at e
  rw [Finset.disjoint_left]
  intro x hxB hxK
  apply hbox
  rw [boxS_runLoc]
  have hxB' : x ∈ RS.clip L β.B := by
    show x ∈ RS.clip L β.B
    simpa [← hqB] using hxB
  have hxS : x ∈ RS.clip L β.S := RS.clip_mono hBS hxB'
  show (boxOf 0 L β.S (QULfGate.boxRad F γ k')).sites ⊆ resBox e
  refine QULfGate.box_sub hxS fun y hy0 hy1 hyx => ?_
  refine hm k' x (hanti hxK) y hy0 hy1 (le_trans hyx ?_)
  have h1 : β.S.hi - β.S.lo + 1 ≤ (QUGSep.gk F.par β.k : ℤ) := QUGSep.len_le hlen
  rw [hβk] at h1
  omega

/-- **The completed side of `QPLR.CClock` at every clock of the local run**, from the local states'
invariants (`StInv`, `MetaInv`: upstream has them only for admissible histories at the rule's mask),
`GateInQ` (from the two-run comparison at earlier clocks), the box families with the gate margin on
`Kg`, and the reach `AllClos (Km k) (Kg k)` of the local state. -/
theorem cclockC_runL (hW : RowWit F par' γ L e r ω H μ j) (hin : GateInQ F par' γ L e r ω)
    {K Kg Km : ℕ → Finset (Fin L)} (hmg : ∀ k, Km k ⊆ Kg k) (hgK : ∀ k, Kg k ⊆ K k)
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hm : QULfGate.GateMarginF F γ L e Kg) (k : ℕ)
    (hst : QULfRun.StInv (runLoc F par' γ L e r ω k)) (hmeta : MetaInv (runLoc F par' γ L e r ω k).Y)
    (hcl : QLShell.AllClos (Km k) (Kg k) (runLoc F par' γ L e r ω k).Y) :
    QULfAsm.CClockC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
      I1Geom.reg0 (decH r.1) K Km k :=
  cclockC_of_inv par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _ (decH r.1) rfl
    (decH_sorted r.1) k (hmg k) (hgK k) hst hmeta (gated_miss_loc hW hin hg1 hm k) hcl

end Loc

end QULfLoc
