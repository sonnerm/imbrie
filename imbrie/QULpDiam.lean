import imbrie.QULkDiam
import imbrie.QULhMeta
import imbrie.QULfVal
import imbrie.I1RLDefs
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QULpDiam · atom diameters on the LOCAL states without `FH.Adm` (worker QULp)

Round of 2026-12-07 21:00, item 3, row `QULp`; log `QU_LP_log.md` §2.

QULk bounds every atom of the formal run `LR.fRun` by `617 a_{k+1}` at `F3` (`QULk.allDiam_fRun`), along
an `FH.Adm` history: LR's metadata invariant `MInv` (positive atoms), QULk's `KindInv` (bare atoms,
tables), and LR5's cell bound `cellCard_aux`. The local history `decH r.1` is not `FH.Adm`
(`QUExt.not_admC_local`). What each ingredient reads of the history:

* `MInv` along the local formal run: QULh's `minv_runL` (sortedness and disjoint stored cells);
* `KindInv` through the strong step: the coarsening of the partition (QULh's `refines_loc`) and the size
  of the NEW cores, `|clip B| ≤ |B| ≤ |S| ≤ ⌊G a_k⌋`: a per-RECORD property ((K3) and (A5)), which every
  record of the local history inherits from the witness's admissible history (`newCore_loc`); so
  `KindInv` IS carried by the strong step at the non-admissible births of the local history
  (`kind_runL`);
* the cell bound: LR5 reads (A1) through `adm_inv_before` only to know that every stored cell is the
  guard of a record of an earlier clock; for the local register this is QUGSep's clock form of the
  stored cells (`QUGSep.mem_cells_sorted`) and the (A5) bound of the witness's records (`cellLen_loc`,
  `cellCard_reg`: LR5's argument from disjoint cells of bounded length).

Results: **`allDiam_formalL`** (every atom of the local formal state at clock `k ≤ j + 1` has diameter
`≤ 617 a_{k+1}` at `F3`), **`allDiam_complL`** (the same for the local completed state, through QULh's
roster identity), and the roster transfers `book_of_rIso`, `bb_of_rIso` used for the completed state. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULp

open ImbrieModel PX PX.PW PX.FH I1RLDefs PX.LR

variable {L : ℕ}

/-! ## 1. The cells of a register with disjoint stored cells of bounded length -/

/-- **LR5's cell bound from disjoint stored cells of length `≤ m`** (no admissibility). -/
theorem cellCard_reg (x : CC) (hcd : x.cells.Pairwise fun c c' => ¬ c.Meets c') {m : ℕ}
    (hlen : ∀ d ∈ x.cells, d.len ≤ m) (c : Fin (oPart (L := L) x).n) :
    ((oPart (L := L) x).cell c).card ≤ max 1 m := by
  set cs := x.cells with hcs
  have key : ∀ a b : Fin L, a ∈ (oPart (L := L) x).cell c →
      b ∈ (oPart (L := L) x).cell c → a ≤ b → b.val + 1 ≤ a.val + max 1 m := by
    intro a b ha hb hab
    have hab' : a.val ≤ b.val := hab
    rcases hab'.eq_or_lt with he | hlt
    · have := le_max_left 1 m; omega
    · have hsame : (oPart (L := L) x).cellOf a = (oPart (L := L) x).cellOf b := by
        rw [Partition.cellOf_eq (P := _) ha, Partition.cellOf_eq (P := _) hb]
      have hs := (I1RLReg.partOf_same_iff cs hab').1 hsame
      have cover : ∀ i : ℤ, (a.val : ℤ) < i → i ≤ b.val → ∃ d ∈ cs, d.lo < i ∧ i ≤ d.hi := by
        intro i h1 h2
        by_contra hno
        have hin : i.toNat ∈ RS.cutSet L cs := by
          simp only [RS.cutSet, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, Or.inr (Or.inr ?_)⟩
          rintro ⟨d, hd, h3, h4⟩
          exact hno ⟨d, hd, by omega, by omega⟩
        exact hs _ hin ⟨by omega, by omega⟩
      obtain ⟨d, hd, hl, hh⟩ := chain_cell cs hcd (a.val : ℤ) b.val (by exact_mod_cast hlt) cover
      have := hlen d hd
      have hl2 : d.len = (d.hi - d.lo + 1).toNat := rfl
      have := le_max_right 1 m
      omega
  by_cases hne : ((oPart (L := L) x).cell c).Nonempty
  · set S := (oPart (L := L) x).cell c
    have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := fun z hz =>
      Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩
    have h1 := Finset.card_le_card hsub
    rw [Fin.card_Icc] at h1
    have h2 := key _ _ (Finset.min'_mem _ hne) (Finset.max'_mem _ hne)
      (Finset.min'_le _ _ (Finset.max'_mem _ hne))
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-! ## 2. The local history: cells, new cores, `KindInv` -/

section Loc
open QPRun QPT1Price QPRLT1
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The stored cells of the local register at clock `t` have at most `⌊G a_t⌋` sites**: each is the
guard of a record of the local history of a clock `< t` (QUGSep's clock form), a record of the witness's
admissible history ((A5), `QUGSep.glen_wit`). -/
theorem cellLen_loc (hW : RowWit F par' γ L e r ω H μ j) (hamono : Monotone (FPar.ofReg F.par).a)
    (t : ℕ) : ∀ d ∈ (fRegFrom (FPar.ofReg F.par).a CC.empty (decH r.1) t).cells,
      d.len ≤ (FPar.ofReg F.par).gl ((FPar.ofReg F.par).a t) := by
  intro d hd
  unfold fRegFrom Hist.before at hd
  rw [QUGSep.mem_cells_sorted _ ((decH_sorted r.1).filter _) ((QUGSep.sep_loc hW).filter _)] at hd
  obtain ⟨β, hβ, rfl, -⟩ := hd
  have hβ' := List.mem_filter.1 hβ
  have hβk : β.k < t := by simpa using hβ'.2
  have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ'.1).1
  exact (QUGSep.glen_wit hW hβH).trans (gl_ofReg_mono F.par (hamono hβk.le))

/-- **The new core of a birth of the local history has at most `⌊G a_k⌋` sites**: `|clip B| ≤ |B| ≤ |S|`
and (A5), per record (the record is one of the witness's). -/
theorem newCore_loc (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ}
    (τ : OTIdx (L := L) ((decH r.1).trips k)) :
    (RS.clip L (oB τ)).card ≤ (FPar.ofReg F.par).gl ((FPar.ofReg F.par).a k) := by
  obtain ⟨β, hβ, hk, he⟩ := QULk.trip_mem τ
  have hB : oB τ = β.B := by
    unfold oB
    rw [he]
    rfl
  have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ).1
  have hBS : β.B.Sub β.S := (hW.2.1.recs β hβH).BS
  rw [hB]
  calc (RS.clip L β.B).card ≤ β.B.len := QULk.card_clip_le _
    _ ≤ β.S.len := QULk.len_le_of_sub hBS
    _ ≤ QUGSep.gk F.par β.k := QUGSep.glen_wit hW hβH
    _ = (FPar.ofReg F.par).gl ((FPar.ofReg F.par).a k) := by rw [hk]; rfl

/-- **`KindInv` along the local formal run** (every clock `≤ j + 1`), WITHOUT `FH.Adm`: the strong step
keeps it at every birth of the local history, admissible for the local run or not (coarsening from
QULh's `refines_loc`, new cores from `newCore_loc`). -/
theorem kind_runL {Cc θ0 β' : ℝ} {Kc : Count.Consts} {s : I1XScript.Sch}
    (hp : LRParHyp (F.Pr γ (QPLR.wL e ω)) F.par (F.n γ) Cc θ0 β' Kc s)
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j) :
    ∀ k ≤ j + 1, QULk.KindInv (max 1 ((FPar.ofReg F.par).gl ((FPar.ofReg F.par).a k)))
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  | 0, _ => QULk.kindInv_fstartY _ _ _ _ _ _ _
  | k + 1, hk => by
    have ih := kind_runL hp hL hW k (by omega)
    obtain ⟨-, hpart, -⟩ := QULh.minv_runL hL hW k (by omega)
    have hco : (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)).st.part.Refines
        (oPart (L := L) (fRegFrom (FPar.ofReg F.par).a CC.empty (decH r.1) (k + 1))) := by
      show (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k).st.part.Refines _
      rw [hpart]
      exact QULh.refines_loc hW (by omega)
    have hgl : (FPar.ofReg F.par).gl ((FPar.ofReg F.par).a k) ≤
        (FPar.ofReg F.par).gl ((FPar.ofReg F.par).a (k + 1)) :=
      gl_ofReg_mono F.par (hp.amono (Nat.le_succ k))
    exact QULk.kindInv_opData _ (F.D L) _ _ _ _ hco (QULk.kindInv_cpass _ _ _ ih) (max_le_max le_rfl hgl)
      (fun τ => (newCore_loc hW τ).trans (hgl.trans (le_max_right _ _)))

end Loc

/-! ## 3. Roster transfers -/

section Roster
variable {Y Y' : GState L}

theorem isBooking_congr {Pt Pt' : Partition L} (hp : Pt = Pt') {b : Finset (Fin Pt.n)}
    {b' : Finset (Fin Pt'.n)} (h : Pt'.phys b' = Pt.phys b) (hb : Pt.IsBooking b) : Pt'.IsBooking b' := by
  subst hp
  rw [QULfVal.phys_inj Pt h]
  exact hb

theorem isPos_of_eraseρ {k k' : AtomKind L} (h : I1ZDefs.eraseρ k' = I1ZDefs.eraseρ k)
    (hk : ∃ p x α I0, k = .pos p x α I0) : ∃ p x α I0, k' = .pos p x α I0 := by
  obtain ⟨p, x, α, I0, rfl⟩ := hk
  cases k' with
  | bare b => simp [I1ZDefs.eraseρ] at h
  | pos p' x' α' I0' => exact ⟨p', x', α', I0', rfl⟩
  | table K ρ => simp [I1ZDefs.eraseρ] at h

/-- **`Book` is roster data**: a renaming of rosters carries it. -/
theorem book_of_rIso (e : I1QRel.RIso Y Y') (h : I1RPShell.Book Y') : I1RPShell.Book Y where
  ord i := isBooking_congr e.part_eq (rOrdBook e i).symm (h.ord (e.eo i))
  anchor i := by
    have h1 := h.anchor (e.eo i)
    rw [rOrdBook e i, (e.ord_meta i).2.1] at h1
    exact h1
  pos j hj := isBooking_congr e.part_eq ((rAtomMeta e j).2).symm
    (h.pos (e.ea j) (isPos_of_eraseρ (rAtomMeta e j).1 hj))

/-- **Pending bookings inside the bases is roster data.** -/
theorem bb_of_rIso (e : I1QRel.RIso Y Y') (h : QULfVal.BB Y') : QULfVal.BB Y := by
  intro q c hc
  obtain ⟨x, hx⟩ := Y.st.part.cell_nonempty c
  have hxb : x ∈ Y.st.part.phys (Y.st.pend.entry q).book := by
    rw [Partition.mem_phys, Partition.cellOf_eq (P := Y.st.part) hx]
    exact hc
  rw [← (rPendBook e q).1] at hxb
  have hxb' : x ∈ Y'.st.part.phys (Y'.st.pend.entry (e.ep q)).base := by
    rw [Partition.mem_phys] at hxb ⊢
    exact h (e.ep q) hxb
  rw [(rPendBook e q).2, Partition.mem_phys, Partition.cellOf_eq (P := Y.st.part) hx] at hxb'
  exact hxb'

end Roster

/-! ## 4. At `F3`: every atom of the local states has diameter `≤ 617 a_{k+1}` -/

section F3
open QPConstEx QXFinal3 QPT1Def QPT1Price QPRLT1
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

/-- **Every atom of the local FORMAL state at clock `k ≤ j + 1` has diameter at most `617 a_{k+1}`**, at
`F3`, from `LegalRunHyp` and the row witness only (no admissibility of the local history). -/
theorem allDiam_formalL
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1) :
    QLPass.AllDiam (617 * aT (k + 1))
      (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r)
        (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k) := by
  have hp := QULk.lrParHyp_F3 P q γ hL (QPLR.wL e ω)
  obtain ⟨hM, hpart, -⟩ := QULh.minv_runL hL hW k hk
  have hcell : ∀ c, ((LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ)
      (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k).st.part.cell c).card ≤
      max 1 ((FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a k)) := by
    rw [hpart]
    exact cellCard_reg _ (QULh.cells_loc hW hk) (cellLen_loc hW hp.amono k)
  have h1 : QLPass.AllDiam (QULk.sT.c * QULk.sT.a k)
      (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r)
        (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k) :=
    QULk.allDiam_mono (QULk.allDiam_of hM (kind_runL hp hL hW k hk) hcell le_rfl
      (QULk.cph_F3 P q γ (QPLR.wL e ω) k)) (boxConst_aux hp k)
  exact h1

/-- **Every atom of the local COMPLETED state at clock `k ≤ j + 1` has diameter at most `617 a_{k+1}`**
(QULh's roster identity `sameRoster_loc`). -/
theorem allDiam_complL
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1) :
    QLPass.AllDiam (617 * aT (k + 1)) (runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) k).Y := by
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).1
  exact QULk.allDiam_of_rIso e' (allDiam_formalL P q hL hW hk)

end F3

end QULp

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULp
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX PX.FH PX.LR QPConstEx QXFinal3 QPT1Def QPT1Price QPRLT1
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

theorem allDiam_formalLg
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1) :
    QLPass.AllDiam (617 * aT (k + 1))
      (LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r)
        (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k) := by
  have hp := QULk.lrParHyp_F3g P q γ hL (QPLR.wL e ω)
  obtain ⟨hM, hpart, -⟩ := QULh.minv_runL hL hW k hk
  have hcell : ∀ c, ((LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ)
      (maskL e r) (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k).st.part.cell c).card ≤
      max 1 ((FPar.ofReg (F3g Crec P q).par).gl ((FPar.ofReg (F3g Crec P q).par).a k)) := by
    rw [hpart]
    exact cellCard_reg _ (QULh.cells_loc hW hk) (cellLen_loc hW hp.amono k)
  have h1 : QLPass.AllDiam (QULk.sT.c * QULk.sT.a k)
      (LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r)
        (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k) :=
    QULk.allDiam_mono (QULk.allDiam_of hM (kind_runL hp hL hW k hk) hcell le_rfl
      (QULk.cph_F3g (Crec := Crec) P q γ (QPLR.wL e ω) k)) (boxConst_aux hp k)
  exact h1

theorem allDiam_complLg
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1) :
    QLPass.AllDiam (617 * aT (k + 1)) (runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) k).Y := by
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).1
  exact QULk.allDiam_of_rIso e' (allDiam_formalLg P q hL hW hk)

end QULp
