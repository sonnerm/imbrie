import imbrie.QULfRun
import imbrie.QULocInv
import imbrie.GFOrd
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.I1RPShell
import imbrie.LR3cAux

/-! # QULfVal · the completed side of `QPLR.CClock`: `interC`, `nearC`, `val` (worker QULf; log §4)

The fields of `QPLR.CClock` at clock `j` that read the completed run's state (before or after its
pass) are `pass.lg` (`QULfRun`), `pass.nearC`, the completed-side clauses of `pass.val`
(`osup`, `asup`, `clos`, the window `rq`), and `interC`. Here:

* `BB` (pending bookings inside the bases): `bb_wRunC` along every run from a start with `BB`, given
  `Book` and (P2) of the states before the pass; **`interC_of`**: `InterOK (wPassC x)` from `Book`, (P2)
  and `BB` of `x.Y` (through `QULocInv.interOK_wPassC` and LR's `p2_cpass`, `bb_cpass`);
* **`part_eq`**: the completed state and its formal run's state have the same partition at every clock
  (at clock `0` both are the start; after a step both are `oPart` of the same register, `QPLR.wRunC_cc`);
  `phys_inj`, `rq_congr`, **`rq_of_part`**: the window clause `rq` of `ValSt` from the equal partitions,
  for every `rq` field (no hypothesis on the window);
* `ValC` (the completed-side clauses of `ValSt`), `valSt_of`; `nearOK_of` (`NearOK` from graded
  finiteness, `Book`, `BB` and the reach `AllClos`, which contains `PosClos`).

At a row witness (`LegalRunHyp`), every clock: **`interC_runT`**, **`nearC_runT`**, **`valC_runT`**: all
proved except the reach `AllClos (Km k) (K k)` of the state, which is the one input. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULfVal

open ImbrieModel PX PX.PW PX.RS I1WRun PX.FC QPRun QPT1Def I1RPShell

variable {L : ℕ}

/-! ## 1. Pending bookings inside the bases, and `InterOK` of the completed pass -/

/-- Pending bookings inside the bases. -/
def BB (Y : GState L) : Prop := ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base

/-- **`CClock.interC` from `Book`, (P2) and `BB` of the state before the pass.** -/
theorem interC_of (par : I1FRun.Params) (W : WPar) {x : WSt L} (hb : Book x.Y) (h2 : PW.P2 x.Y)
    (hbb : BB x.Y) : I1RLRun.InterOK (wPassC par W x) :=
  (QULocInv.interOK_wPassC par W x).2
    ⟨PX.LR.p2_cpass W.P x.Y (I1JPass.IsLongF W.P x.Y.st) hb h2,
      PX.LR.bb_cpass W.P x.Y (I1JPass.IsLongF W.P x.Y.st) hbb⟩

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **`BB` along `wRunC`** from a start with `BB`, given `Book` and (P2) of the states before the
pass. -/
theorem bb_wRunC (h0 : BB Y0) (hb : ∀ j, Book (wRunC par W D ω o Y0 F0 H j).Y)
    (h2 : ∀ j, PW.P2 (wRunC par W D ω o Y0 F0 H j).Y) : ∀ j, BB (wRunC par W D ω o Y0 F0 H j).Y
  | 0 => h0
  | j + 1 => fun q =>
    (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.rebook_mono _
      ((interC_of par W (hb j) (h2 j) (bb_wRunC h0 hb h2 j)).2 q.1)

/-- **The completed state and its formal run's state have the same partition**, at every clock. -/
theorem part_eq (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) :
    ∀ j, (wRunC par W D ω o Y0 F0 H j).Y.st.part = (QPLR.fZ W D Y0 F0 H j).st.part
  | 0 => rfl
  | j + 1 => by
    have e1 : (wRunC par W D ω o Y0 F0 H (j + 1)).Y.st.part =
        PX.FH.oPart (L := L) (FH.Reg.cc (wRunC par W D ω o Y0 F0 H (j + 1)).F) := rfl
    have e2 : (QPLR.fZ W D Y0 F0 H (j + 1)).st.part =
        PX.FH.oPart (L := L) (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) := rfl
    rw [e1, e2, QPLR.wRunC_cc par W D ω o Y0 F0 H hk hs (j + 1)]

end Run

/-! ## 2. The window clause -/

/-- The physical sites determine a booking. -/
theorem phys_inj (Pt : Partition L) {b b' : Finset (Fin Pt.n)} (h : Pt.phys b = Pt.phys b') :
    b = b' := by
  ext c
  obtain ⟨x, hx⟩ := Pt.cell_nonempty c
  have h1 : c ∈ b ↔ x ∈ Pt.phys b := by rw [Pt.mem_phys, Pt.cellOf_eq hx]
  have h2 : c ∈ b' ↔ x ∈ Pt.phys b' := by rw [Pt.mem_phys, Pt.cellOf_eq hx]
  rw [h1, h2, h]

/-- The window of a booking depends only on the partition and the booking's sites. -/
theorem rq_congr (P : Params) {Pt Pt' : Partition L} (hp : Pt = Pt') {b : Finset (Fin Pt.n)}
    {b' : Finset (Fin Pt'.n)} (h : Pt'.phys b' = Pt.phys b) (k : ℕ) :
    P.rq L Pt' b' k = P.rq L Pt b k := by
  subst hp
  rw [phys_inj Pt h]

/-- **The window clause `rq` of `ValSt`** for two states with the same partition and the same
parameters, every `rq` field. -/
theorem rq_of_part (P : Params) {K K' : Finset (Fin L)} {Y Y' : GState L}
    (hp : Y.st.part = Y'.st.part) :
    ∀ (e : I1RLDefs.LocIso K' Y Y') (g : I1RLDefs.OSub K' Y), Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K →
      P.rq L Y'.st.part (Y'.st.ord.entry (e.eo g).1).book Y'.st.k =
        P.rq L Y.st.part (Y.st.ord.entry g.1).book Y.st.k := by
  intro e g _
  rw [e.k_eq]
  exact rq_congr P hp (e.eo_book g) _

/-! ## 3. The completed side of `ValSt` and `NearOK` -/

/-- **The completed-side clauses of `QLRun.ValSt P P Km K Y Y'`** (`Y` the completed state, `Y'` its
formal run's state): record and atom supports of `Y`, the reach `AllClos Km K Y`, the window. -/
structure ValC (P : Params) (Km K : Finset (Fin L)) (Y Y' : GState L) : Prop where
  osup : ∀ i, MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op
  asup : ∀ j, MFI.SupportedOn (Y.st.part.phys (Y.st.atom j).book) (Y.st.atom j).op
  clos : QLShell.AllClos Km K Y
  rq : ∀ (e : I1RLDefs.LocIso K Y Y') (g : I1RLDefs.OSub K Y), Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ Km →
    P.rq L Y'.st.part (Y'.st.ord.entry (e.eo g).1).book Y'.st.k =
      P.rq L Y.st.part (Y.st.ord.entry g.1).book Y.st.k

/-- **`ValSt` from its completed side and the formal side's `asup'`, `clos'`.** -/
theorem valSt_of {P : Params} {Km K : Finset (Fin L)} {Y Y' : GState L} (h : ValC P Km K Y Y')
    (asup' : ∀ j, MFI.SupportedOn (Y'.st.part.phys (Y'.st.atom j).book) (Y'.st.atom j).op)
    (clos' : QLShell.AllClos Km K Y') : QLRun.ValSt P P Km K Y Y' :=
  ⟨QLShell.SameVal.refl P, h.osup, h.asup, asup', h.clos, clos', h.rq⟩

/-- **`NearOK` from graded finiteness, `Book`, `BB` and the reach `AllClos`** (which contains
`PosClos`). -/
theorem nearOK_of {P : Params} {Km K : Finset (Fin L)} {Y : GState L} (hgf : Y.st.GradedFinite)
    (hb : Book Y) (hbb : BB Y) (hcl : QLShell.AllClos Km K Y) : I1RPPass.NearOK P Km K Y :=
  ⟨I1RPRun.selFin_of_gf hgf, hb, fun j _ hj => hcl j hj, hbb⟩

/-! ## 4. Along the witness's completed run -/

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {e : CD.Key} {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- The metadata facts of the witness's run used below: `Book`, (P2), graded finiteness, `BB`. -/
theorem meta_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    Book (runT F par' γ L ω μ H k).Y ∧ PW.P2 (runT F par' γ L ω μ H k).Y ∧
      (runT F par' γ L ω μ H k).Y.st.GradedFinite ∧ BB (runT F par' γ L ω μ H k).Y := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, -, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have hH : I1Geom.Adm (WT F par' γ ω).par H := (GF.adm_of_admC hA).1
  have hs := GF.startM_fstartY hY 0 L (F.plus L)
  have hI := FC.startY_inv_of hY 0 L (F.plus L)
  have est : (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)).st =
      (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st := by
    rw [← FC.strip_startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)]
    rfl
  have hgf0 : (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)).st.GradedFinite := by
    rw [est]
    exact hI.inv.gf
  have hbb0 : BB (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) := by
    intro q
    revert q
    rw [est]
    intro q
    exact (hI.inv.wf.j0.pend q).2.2.2
  have hM := GF.runM_wRunC (par := par') (D := F.D L) (ω := ω) (o := 0) hP hH hs
  have hbk : ∀ k, Book (wRunC par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0 H k).Y :=
    fun k => ⟨(hM k).roster.st.ordBk, (hM k).roster.st.ordAnc, fun j hj => by
      obtain ⟨p, x, α, I0, hk⟩ := hj
      exact (hM k).roster.st.posBk j p x α I0 hk⟩
  have hp2 : ∀ k, PW.P2 (wRunC par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0 H k).Y :=
    fun k => (hM k).roster.p2
  exact ⟨hbk k, hp2 k, (GF.ordGF_wRunC hP hH hs hgf0 k).1,
    bb_wRunC par' (WT F par' γ ω) (F.D L) ω 0 _ I1Geom.reg0 H hbb0 hbk hp2 k⟩

/-- **`CClock.interC` at every clock of the witness's completed run.** -/
theorem interC_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    I1RLRun.InterOK (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)) :=
  have h := meta_runT hL hW k
  interC_of par' (WT F par' γ ω) h.1 h.2.1 h.2.2.2

/-- **`CClock.pass.nearC` at every clock of the witness's completed run**, given the reach
`AllClos (Km k) (K k)` of the state. -/
theorem nearC_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j) (k : ℕ) {Km K : Finset (Fin L)}
    (hcl : QLShell.AllClos Km K (runT F par' γ L ω μ H k).Y) :
    I1RPPass.NearOK (WT F par' γ ω).P Km K (runT F par' γ L ω μ H k).Y :=
  have h := meta_runT hL hW k
  nearOK_of h.2.2.1 h.1 h.2.2.2 hcl

/-- **The completed side of `CClock.pass.val` at every clock of the witness's completed run**, given
the reach `AllClos (Km k) (K k)` of the state: record supports (GF's `SInv`), atom supports
(`QUDRSupp.supp_rowWit`), the window (`rq_of_part`, `part_eq`). -/
theorem valC_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j) (k : ℕ) {Km K : Finset (Fin L)}
    (hcl : QLShell.AllClos Km K (runT F par' γ L ω μ H k).Y) :
    ValC (WT F par' γ ω).P Km K (runT F par' γ L ω μ H k).Y
      (QPLR.fZ (WT F par' γ ω) (F.D L) (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
        I1Geom.reg0 H k) :=
  ⟨(QULfRun.stInv_runT hL hW k).osup, (QUDRSupp.supp_rowWit hL hW k).1, hcl,
    rq_of_part _ (part_eq par' (WT F par' γ ω) (F.D L) ω 0 _ I1Geom.reg0 H rfl
      (QUGSep.admG_wit hW).1 k)⟩

end Wit

end QULfVal
