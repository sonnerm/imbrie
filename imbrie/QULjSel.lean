import imbrie.QULeIso
import imbrie.GFO1Aux
import imbrie.QPRLT1
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.I1ZSkel
import imbrie.I1ZDefs
import imbrie.I1YDefs
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.I1RPRun

/-! # QULjSel · `PrinRestD.selFin`: the local state is graded finite at every clock (worker QULj)

Round of 2026-12-07 20:00, Item 3, row `QULj`. Log: `QU_LJ_log.md` §2.

`Weak.selSet P X` is finite as soon as the ordinary ledger of `X` is graded finite
(`I1RPRun.selFin_of_gf`). Graded finiteness is carried along every completed run `FC.wRunC`:

* `gf_startStYm`, `pendGF_startStYm`: the canonical start `FC.startStYm` at a FREE mask `μ` has finitely
  many ordinary and pending records of each grade (the roster's prefix families, `SB.sbhp_fd_*`, are
  graded finite at every mask; names and grades through `FC.ordIsoYm`, `FC.origOLYm`). Upstream had
  this only at the sample's own mask (`I1YInvB.y_gf`, through `HypY`).
* `gf_stepData'`: a birth step keeps graded finiteness, given per-grade finiteness of the pending
  records of the state it acts on (`GF.o1_stepData` with `pendGF` in place of the roster invariant).
* **`gf_wRunC`**: along `wRunC` from a start at PX clock `1` that is graded finite with graded finite
  pending stock, for a clock-sorted history and valid parameters; the pending stock after each pass
  through QULe's run-level roster identity (`QULe.sameRoster_run`, `pendGF_of_rIso`). No
  admissibility, no gate, no mask condition.
* `gf_runL`: every clock of the local run of every row, at every input (local mask `maskL e r`, local
  history `decH r.1`, sorted by `decH_sorted`).
* **`selFin_of`**: the field `QULd.PrinRestD.selFin` from `(F.P γ).Valid` (the row witness is not used).

Everything here is proved from `(F.P γ).Valid`; at `F3` that is `QUDRFin.legal_F3` (in `QULjFin`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULj

open MBL ImbrieModel PX PX.PW PX.RS I1OpStep I1WRun PX.FC I1ZSkel I1ZDefs I1YDefs

variable {L : ℕ}

/-! ## 1. The canonical start at a free mask -/

section Start
variable (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)

theorem ordTermYm_sk (i : OrdIdxR (sOutYm P μ o L)) :
    skOf (ordTermYm P n μ ω o L i) = (ordRT _ i).sk :=
  (ordIsoYm P n μ ω o L).sk_symm i.1

theorem pendTermYm_sk (q : PendIdxR (sOrigsYm P μ o L)) :
    skOf (pendTermYm P n μ ω o L q) = (pendRT _ q).sk :=
  ((origOLYm P n μ ω o L).get (origIdxYm P n μ ω o L q.1)).sk_symm q.2.1

/-- **The ordinary ledger of the canonical start is graded finite, at every mask.** -/
theorem gf_startStYm (plus : Config L) : (startStYm P n μ ω o L plus).GradedFinite := by
  intro p
  have hfd : SB.SbhpFD (ordFamYm P n μ ω o L) :=
    SB.sbhp_fd_add (SB.sbhp_fd_ofList _) (SB.sbhp_fd_tailFam _ (SB.sbhp_tok_run _ _ _ _ _ _ _ _ _))
  have hinj : Function.Injective
      (fun i : OrdIdxY (sOutYm P μ o L) => (ordIsoYm P n μ ω o L).e.symm i.1.1) :=
    fun i j h => Subtype.ext (Subtype.ext ((ordIsoYm P n μ ω o L).e.symm.injective h))
  refine ((hfd p).preimage hinj.injOn).subset ?_
  intro i hi
  have hi' : (ordRT _ i.1).deg = p := hi
  have h := sk_eq_iff.mp (ordTermYm_sk P n μ ω o L i.1)
  show (ordTermYm P n μ ω o L i.1).degree = p
  rw [h.1]
  exact hi'

/-- **The pending stock of the canonical start is graded finite, at every mask.** -/
theorem pendGF_startStYm (plus : Config L) : I1QPass.PendGF (startStYm P n μ ω o L plus) := by
  intro p
  let g : PendIdxY (sOrigsYm P μ o L) → Σ r : Fin (origsYm P n μ ω o L).length,
      ((origsYm P n μ ω o L).get r).fam.idx := fun q =>
    ⟨origIdxYm P n μ ω o L q.1.1,
      ((origOLYm P n μ ω o L).get (origIdxYm P n μ ω o L q.1.1)).e.symm q.1.2.1⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨r, i, hi⟩, hl⟩ ⟨⟨r', i', hi'⟩, hl'⟩ he
    have h1 : r = r' := Fin.ext (congrArg (fun x => x.1.val) he)
    subst h1
    have h2 := eq_of_heq (Sigma.ext_iff.mp he).2
    have h3 := ((origOLYm P n μ ω o L).get (origIdxYm P n μ ω o L r)).e.symm.injective h2
    subst h3
    rfl
  have hB : Set.Finite {x : Σ r : Fin (origsYm P n μ ω o L).length,
      ((origsYm P n μ ω o L).get r).fam.idx |
        (((origsYm P n μ ω o L).get x.1).fam.term x.2).degree = p} := by
    have : {x : Σ r : Fin (origsYm P n μ ω o L).length, ((origsYm P n μ ω o L).get r).fam.idx |
        (((origsYm P n μ ω o L).get x.1).fam.term x.2).degree = p} ⊆
        ⋃ r : Fin (origsYm P n μ ω o L).length, Sigma.mk r ''
          {i | (((origsYm P n μ ω o L).get r).fam.term i).degree = p} := by
      rintro ⟨r, i⟩ hx
      exact Set.mem_iUnion.2 ⟨r, ⟨i, hx, rfl⟩⟩
    refine Set.Finite.subset ?_ this
    exact Set.finite_iUnion (fun r => (SB.sbhp_fd_prun P.χ n (SB.K P) μ P.γ ω o L (SB.K P) _
      (List.get_mem _ _) p).image _)
  refine (hB.preimage hg.injOn).subset ?_
  intro q hq
  have hq' : (pendRT _ q.1).deg = p := hq
  have h := sk_eq_iff.mp (pendTermYm_sk P n μ ω o L q.1)
  show (pendTermYm P n μ ω o L q.1).degree = p
  rw [h.1]
  exact hq'

end Start

/-! ## 2. Along the completed run -/

/-- **A birth step keeps graded finiteness** of the ordinary ledger, given per-grade finiteness of the
pending records it may release (`GF.o1_stepData` without the roster invariant). -/
theorem gf_stepData' (P : Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hpf : I1QPass.PendGF Z.st) (hG : Z.st.GradedFinite) :
    (stepData P D Z R' bs).out.st.GradedFinite := by
  intro p
  have h1 : Set.Finite (Sum.inl '' {i | (Z.st.ord.entry i).grade = p} :
      Set (stepData P D Z R' bs).outSt.ord.idx) := (hG p).image _
  have h2 : Set.Finite {q : (stepData P D Z R' bs).Rel | (Z.st.pend.entry q.1).grade = p} :=
    ((hpf p).preimage Subtype.val_injective.injOn)
  refine (h1.union (h2.image Sum.inr)).subset ?_
  intro i hi
  rcases i with i | q
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨q, hi, rfl⟩

/-- **Graded finiteness along `wRunC`**: from a start at PX clock `1`, graded finite with graded finite
pending stock, along every clock-sorted history, for valid parameters. -/
theorem gf_wRunC {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hP : W.P.Valid) (hpgf : I1QPass.PendGF Y0.st)
    (h0 : Y0.st.GradedFinite) : ∀ j, (wRunC par W D ω o Y0 F0 H j).Y.st.GradedFinite := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    obtain ⟨e⟩ := (QULe.sameRoster_run (par := par) (D := D) (ω := ω) (o := o) (F0 := F0) hk hs hP
      hpgf j).2
    have hZ : I1QPass.PendGF (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st :=
      I1JIso.pendGF_gpassF hP _ (I1JRun.pendGF_runF hP D _ Y0 _ H hpgf j)
    have hpf : I1QPass.PendGF (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st :=
      QULe.pendGF_of_rIso e hZ
    exact gf_stepData' W.P D _ _ _ hpf (GF.o1a_cpassC W.P hP _ _ _ ih)

/-! ## 3. The local run of a row, and the field `selFin` -/

section Local
open QPRun QPT1Def QPT1Price QPRLT1

/-- **Every clock of the local run of every row is graded finite**, at every input. -/
theorem gf_runL (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (hV : (F.P γ).Valid) (L : ℕ)
    (e : CD.Key) (r : RowKey) (x : coords e → ℝ) (j : ℕ) :
    (runL F par' γ L e r x j).Y.st.GradedFinite :=
  gf_wRunC (par := par') (W := WT F par' γ (ofBox e x)) (D := F.D L) (ω := ofBox e x) (o := 0)
    (Y0 := fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1) rfl (decH_sorted r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hV)
    (pendGF_startStYm _ _ _ _ _ _ _) (gf_startStYm _ _ _ _ _ _ _) j

/-- **Every clock of the witness's completed run is graded finite** (any mask, any sorted history). -/
theorem gf_runT (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (hV : (F.P γ).Valid) (L : ℕ)
    (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (j : ℕ) : (runT F par' γ L ω μ H j).Y.st.GradedFinite :=
  gf_wRunC (par := par') (W := WT F par' γ ω) (D := F.D L) (ω := ω) (o := 0)
    (Y0 := fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) (F0 := I1Geom.reg0) (H := H) rfl hs
    (PX.SJ.withRq_valid F.bp (F.P γ) ω 0 hV)
    (pendGF_startStYm _ _ _ _ _ _ _) (gf_startStYm _ _ _ _ _ _ _) j

/-- **The field `QULd.PrinRestD.selFin`** (`QPLR.wL e ω = ofBox e (sample (coords e) ω)`), from
`(F.P γ).Valid` alone: the selected set of every state of the local run is finite. -/
theorem selFin_of (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (hV : (F.P γ).Valid) :
    ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
      (Weak.selSet (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st).Finite :=
  fun L e r _ _ _ _ _ => I1RPRun.selFin_of_gf (gf_runL F par' γ hV L e r _ _)

end Local

end QULj
