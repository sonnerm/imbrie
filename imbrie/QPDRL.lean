import imbrie.QUPreAe
import imbrie.QUDRBirth
import imbrie.QPDRA2Ext
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QPDRL · the field `dr` at the later clocks: frozen statements (package DRLATE)

Log: `QP_DRLATE_log.md`. Work order: `DR_workorder_late.md`.

Frozen statements for `QPDRA2.DRT1HypPair (F3 P q) q.par1 γ`:
* the **first-clock** input (`FirstStmt`, the `hpre` of `QUPreAe.drT1HypAe_of_clock0`; package DER,
  being closed by `QPDerJet`/`QPDerPref`), and
* at the **later clocks** (`jOf F.par e ≠ 0`):
  - `ExtLateStmt` (M3: `Fr'' = Fe` on `Dr''`);
  - the **free/core choice** (DR §§8–9), made here by a case split on the existence of a
    *changed free site* (`ChangedFree`): a site where the labels differ that lies in no core
    quantum interval of the local register at the row's clock, at every point of `Dr''`;
  - `LateFreeStmt` (DRA2's pairwise bound at the field coordinate `h_d` of such a site);
  - `LateCoreStmt` (M4 for the actual birth block, `m ≥ 1`, `|S| ≤ C_Q m`, and the pairwise bound
    of `Fe − Λ` at the rate `3 b̃^{τ m}`), when no changed site is free;
  - the run constants (`RunConstStmt`, `RunConstStmtg`), `BirthsInQStmt`, and `rho_add`/`rho_const_mul`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel

namespace QPDRL
open QPT1Price QPRLT1 QPRLK QPDRA2

/-! ## 1. Free sites and the frozen statements -/

section Stmts
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- The labels of the row differ at `d`. -/
abbrev Changed {L : ℕ} (r : RowKey'') (d : Fin L) : Prop :=
  (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d

/-- **`d` is free at `x`**: it lies in no quantum interval of a core of the local register at the
row's clock (the register is syntax, `QU_DR_log.md` S1; stated at each `x` to avoid relying on it). -/
def FreeSite (L : ℕ) (e : CD.Key) (r : RowKey'') (x : coords e → ℝ) (d : Fin L) : Prop :=
  ∀ c ∈ (runL F par' γ L e r.1 x (jOf F.par e)).F.cores, d ∉ PX.RS.clip L c.iv

/-- **A changed free site** of the row: labels differ at `d`, and `d` is free at every point of
`Dr''`. Its existence selects the free-label disjunct (DR §8 (8.3)); otherwise the core one (§§9–10). -/
def ChangedFree (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (d : Fin L) : Prop :=
  Changed r d ∧ ∀ x ∈ Dr'' F par' γ L e n r, FreeSite F par' γ L e r x d

/-- **FROZEN. The first-clock input** (exactly `hpre` of `QUPreAe.drT1HypAe_of_clock0`): at a
witnessed new row of the first clock all of whose changed sites are hard, `PrefDer` at one of them. -/
def FirstStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e = 0 →
    (∀ d : Fin L, Changed r d → ((d : ℕ) : ℤ) ∈ r.1.2.1) →
    ∃ (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e), Changed r d ∧
      QUPreAe.PrefDer F γ L e r.1 d hd

/-- **FROZEN. M3 at the later clocks**: on `Dr''`, the row value is the principal-free `Fe`. Route:
`QUDRExt.ext_of_localAdm` (or `QUT1Ref.Fr''_eq_Fe` with `AtomSupp` of the local state). -/
def ExtLateStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, Fr'' F par' γ L e n r x = QUT1Ref.Fe F par' γ L e r.1 x

/-- **FROZEN. The free-label pairwise bound at the later clocks** (DR (8.3) in pairwise form): at a
changed free site `d`, along the field coordinate `h_d`, `Fe − a h_d` (`a = ±2`) moves by at most
`2/5 |Δh_d|` between any two points of `Dr''` on one `h_d`-line (the segment may leave `Dr''`). -/
def LateFreeStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ d : Fin L, ChangedFree F par' γ L e n r d →
    ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e,
      PairLip (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} (fun _ => 2 / 5) (Dr'' F par' γ L e n r)
        (fun x => QUT1Ref.Fe F par' γ L e r.1 x - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd))

/-- **FROZEN. The pure-core row at the later clocks** (DR §§9–10), when no changed site is free:
M4 data (`QUDRBirth.CoreM4`; to be produced by `QUDRBirth.BirthRun.toBlock` for the actual birth
block `K_B` of the least-tag genuinely changed core), the tag `m ≥ 1`, `|S| ≤ C_Q m`, and the
pairwise bound of `Fe − Λ` at the per-coordinate rate `3 b̃^{τ m}` (DR (10.1)). -/
def LateCoreStmt (C : I1BRun.Consts) (dstar CQ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∀ d : Fin L, ¬ ChangedFree F par' γ L e n r d) →
    ∃ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r), 1 ≤ M.m ∧ (M.S.card : ℝ) ≤ CQ * M.m ∧
      PairLip (QPDRA.Ar (F.n γ).τ0 e r.1) M.S (fun _ => 3 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m))
        (Dr'' F par' γ L e n r)
        (fun x => QUT1Ref.Fe F par' γ L e r.1 x - QPDR.eigΛ M.K M.ia M.ib x)

/-- **FROZEN. Every birth read by the row's state has its box in `Q`**, so `Dr''` (through
`BirthTestsIn`) tests its gap at every point. Needed by the endpoint frame bound: a birth of
`decH` whose box leaves `Q` has an untested gap on `Dr''` (log §2 (b), caveat C1). -/
def BirthsInQStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    ∀ j < jOf F.par e, ∀ q ∈ I1OpRun.birthsAt (decH r.1.1) j, ∀ x ∈ Dr'' F par' γ L e n r,
      (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
        (QUDRBirth.zL F par' γ L e r.1 j x).st.k q.2.2).sites ⊆ QPT1Def.resBox e

end Stmts

/-- **FROZEN. The run constants at `F3`** (the hypotheses of `QPDRA2.drConsts_F3` other than `F3`'s
own facts): `0 < b̃ ≤ 1/6`, `b̃ ≤ ε^{β_B/2}`, `d_* ≥ 0`, `δ = q.δ`. -/
def RunConstStmt (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (C : I1BRun.Consts) (βB dstar : ℝ) :
    Prop :=
  0 < C.bt ∧ C.bt ≤ 1 / 6 ∧ C.bt ≤ ((QXFinal3.F3 P q).P γ).ε ^ (βB / 2) ∧ 0 ≤ dstar ∧
    βB * min 1 (dstar / C.Cbox) / 2 - (QXFinal3.F3 P q).bp.κB = q.δ ∧ 0 < q.δ

/-! ## 2. Pairwise rate helpers -/

section Frames
variable {κ : Type*}

theorem rho_add (S : Finset κ) (β β' : κ → ℝ) (x y : κ → ℝ) :
    rho S (fun c => β c + β' c) x y = rho S β x y + rho S β' x y := by
  unfold rho
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem rho_const_mul (S : Finset κ) (t : ℝ) (x y : κ → ℝ) :
    rho S (fun _ => t) x y = t * rho S (fun _ => 1) x y := by
  unfold rho
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

end Frames

end QPDRL

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPDRL
variable (Crec : QRPC.ConstRec)

def RunConstStmtg (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (C : I1BRun.Consts) (βB dstar : ℝ) :
    Prop :=
  0 < C.bt ∧ C.bt ≤ 1 / 6 ∧ C.bt ≤ ((QXFinal3.F3g Crec P q).P γ).ε ^ (βB / 2) ∧ 0 ≤ dstar ∧
    βB * min 1 (dstar / C.Cbox) / 2 - (QXFinal3.F3g Crec P q).bp.κB = q.δ ∧ 0 < q.δ

end QPDRL
