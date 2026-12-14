import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QCRem

/-! # QCTab · the canonical table of the core read at the row's labels is `Λ` (gap (i) of `QCRem`)

`QCRem.Lam` is the eigenvalue difference of the frozen run's own birth matrix of the core. The remainder form
needs: **the table of the core contributes to the row value `Φ` exactly `Λ`**. On the definitions:

* `canonTab_diag`: the diagonal entry of `QUO2aRun.canonTab Q A` at a configuration `s` is the sorted
  eigenvalue `QUGaugeBorel.eig` of the slice of `A` at the context of `s`, at the inside label of `s`.
* `lam_eq_eig`: `I1WRun.lam K B S y = QUGaugeBorel.eig (slice B K (ctxOut B S y))` (the same `dite`).
* `canonTab_lam`: hence, at a configuration whose context off `B` is `ctxOut B S y`,
  `(canonTab B K s s).re = I1WRun.lam K B S y (inside label of s)`.
* `outAtom_canon`: in the provider step, a new table written canonically has operator
  `canonTab (clip L B_τ) (Atab τ)` (`QUO2aRun.outAtom`, `stepDataT`).
* `eref_eq_sum`, `eref_diff_split`: `Weak.eref X s = Σ_j Re (atom_j)_{ss}` (`State.D = Σ_j atom_j`), so the
  difference of the reference energies at two labels splits into one atom plus the others.
* **`feR_eq_lam_add`**: if the table atom of the core is still an atom `j₀` of the row's state with the
  canonical operator of the core's birth matrix (`hpers`: PERSISTENCE: the core was written canonically,
  `Atab τ = birthOp`, and was not absorbed by a later birth), and the row's two labels restrict to
  `(za, ctxOut yc)` and `(zb, ctxOut yc)` on the block of the core, then
  `FeR = (lamR za − lamR zb) + Σ_{j ≠ j₀} (Re (atom_j)_{uu} − Re (atom_j)_{vv})`:
  the row value is `Λ` plus the contribution of the other atoms of the row's state.
  `psi_eq_rest`: the same for `Φ` and `QCRem.Lam`: `Ψ = Φ − Λ` is the sum over the other atoms.

Only the canonical table mode gives this: a table written as `T K T*` by a frozen rotation has diagonal
`diag(U K U*)`, which is not the eigenvalue pair unless `U` diagonalises `K`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QCTab
open QPT1Price QPRLT1 QUO2aRun QUO2a QCRem I1OpStep I1WRun

variable {L : ℕ}

/-! ## 1. The diagonal of a canonical table -/

/-- **The diagonal of a canonical table**: at `s`, the sorted eigenvalue of the slice at the context of `s`,
at the inside label of `s`. -/
theorem canonTab_diag (Q : Finset (Fin L)) (A : Op L) (s : Config L) :
    canonTab Q A s s =
      ((QUGaugeBorel.eig (BHFibers.slice Q A (BHFibers.labels Q s).2) (BHFibers.labels Q s).1 : ℝ) :
        ℂ) := by
  unfold canonTab
  rw [BHFibers.entry]
  simp

/-- `I1WRun.lam` is `QUGaugeBorel.eig` of the slice at the context `ctxOut B S y`. -/
theorem lam_eq_eig (K : Op L) (B S : Finset (Fin L)) (y : I1FEmb.Cfg (S \ B)) :
    I1WRun.lam K B S y = QUGaugeBorel.eig (BHFibers.slice B K (ctxOut B S y)) := by
  unfold I1WRun.lam QUGaugeBorel.eig
  split_ifs <;> rfl

/-- **The canonical table read at a configuration over the context `ctxOut B S y` is `lam`.** -/
theorem canonTab_lam (K : Op L) (B S : Finset (Fin L)) (y : I1FEmb.Cfg (S \ B)) (s : Config L)
    (hs : (BHFibers.labels B s).2 = ctxOut B S y) :
    (canonTab B K s s).re = I1WRun.lam K B S y (BHFibers.labels B s).1 := by
  rw [canonTab_diag, hs, lam_eq_eig]
  simp

/-- **In the provider step a table written canonically has the operator `canonTab (clip L B_τ) (Atab τ)`.** -/
theorem outAtom_canon (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) (τ : (stepDataT P Z R' bs t).tIdx)
    (h : cn τ = true) :
    (outAtom (stepDataT P Z R' bs t) cn (.inr τ)).op =
      canonTab (clip L (tB τ)) ((stepDataT P Z R' bs t).Atab τ) := by
  show (cond (cn τ)
      (⟨canonTab ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).Atab τ),
        .table ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).rho τ),
        {(stepDataT P Z R' bs t).tCell τ}⟩ : Atom L (stepDataT P Z R' bs t).part.n)
      ((stepDataT P Z R' bs t).toStrongData.out.atom (.inr τ))).op = _
  rw [h]
  rfl

/-! ## 2. The reference energy as a sum over atoms -/

/-- `Weak.eref X s = Σ_j Re (atom_j)_{ss}`. -/
theorem eref_eq_sum (X : State L) (s : Config L) :
    Weak.eref X s = ∑ j, ((X.atom j).op s s).re := by
  unfold Weak.eref State.D
  rw [Matrix.sum_apply, Complex.re_sum]

/-- The difference of the reference energies at two labels: one atom, plus the others. -/
theorem eref_diff_split (X : State L) (j₀ : X.aIdx) (s s' : Config L) :
    Weak.eref X s - Weak.eref X s' =
      (((X.atom j₀).op s s).re - ((X.atom j₀).op s' s').re) +
        ∑ j ∈ Finset.univ.erase j₀, (((X.atom j).op s s).re - ((X.atom j).op s' s').re) := by
  rw [eref_eq_sum, eref_eq_sum, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]

/-! ## 3. Gap (i): the row value is `Λ` plus the other atoms -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key) (r : RowKey)

/-- **Gap (i) of `QCRem`.** In the provider run `runR … R cn`, suppose the table atom of the core is the atom
`j₀` of the row's state, with the canonical operator of the core's birth matrix at the post-pass state of the
core's clock (`hpers`: the core was written canonically with `Atab = birthOp`, and no later birth absorbed
it), and the row's labels restrict on the block of the core to `(za, ctxOut yc)`, `(zb, ctxOut yc)`. Then the
row value is the eigenvalue difference `lamR za − lamR zb` plus the contribution of the other atoms. -/
theorem feR_eq_lam_add (cd : CoreDat L) (R : Prov L) (cn : TabMode) (x : coords e → ℝ)
    (j₀ : (runR F par' γ L e r R cn x (jOf F.par e)).Y.st.aIdx)
    (hpers : ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j₀).op =
      canonTab (RS.clip L cd.q.2.1)
        (birthOp (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x cd.k) cd.q.1 cd.q.2.1))
    (hu : BHFibers.labels (RS.clip L cd.q.2.1) (labL r.2.2.1) =
      (cd.za, ctxOut (RS.clip L cd.q.2.1) (RS.clip L cd.q.2.2) cd.yc))
    (hv : BHFibers.labels (RS.clip L cd.q.2.1) (labL r.2.2.2) =
      (cd.zb, ctxOut (RS.clip L cd.q.2.1) (RS.clip L cd.q.2.2) cd.yc)) :
    FeR F par' γ L e r R cn x =
      (lamR F par' γ L e r cd R cn x cd.za - lamR F par' γ L e r cd R cn x cd.zb) +
        ∑ j ∈ Finset.univ.erase j₀,
          ((((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j).op (labL r.2.2.1)
              (labL r.2.2.1)).re -
            (((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j).op (labL r.2.2.2)
              (labL r.2.2.2)).re) := by
  unfold FeR
  rw [eref_diff_split _ j₀, hpers,
    canonTab_lam _ _ _ cd.yc (labL r.2.2.1) (by rw [hu]),
    canonTab_lam _ _ _ cd.yc (labL r.2.2.2) (by rw [hv]), hu, hv]
  rfl

/-- **`Ψ = Φ − Λ` is the sum over the other atoms**, under the persistence hypothesis at the provider of
`Φ` (births of `T` frozen at `p`, the others in-run at `y`). -/
theorem psi_eq_rest (cd : CoreDat L) (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ)
    (p : Bix → Frm L)
    (j₀ : (runR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y
      (jOf F.par e)).Y.st.aIdx)
    (hpers : ((runR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y
        (jOf F.par e)).Y.st.atom j₀).op =
      canonTab (RS.clip L cd.q.2.1)
        (birthOp (F.Pr γ (ofBox e y))
          (zR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y cd.k) cd.q.1 cd.q.2.1))
    (hu : BHFibers.labels (RS.clip L cd.q.2.1) (labL r.2.2.1) =
      (cd.za, ctxOut (RS.clip L cd.q.2.1) (RS.clip L cd.q.2.2) cd.yc))
    (hv : BHFibers.labels (RS.clip L cd.q.2.1) (labL r.2.2.2) =
      (cd.zb, ctxOut (RS.clip L cd.q.2.1) (RS.clip L cd.q.2.2) cd.yc)) :
    Phi F par' γ L e r T cn y p - Lam F par' γ L e r cd T cn y p =
      ∑ j ∈ Finset.univ.erase j₀,
        ((((runR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y
              (jOf F.par e)).Y.st.atom j).op (labL r.2.2.1) (labL r.2.2.1)).re -
          (((runR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y
              (jOf F.par e)).Y.st.atom j).op (labL r.2.2.2) (labL r.2.2.2)).re) := by
  unfold Phi Lam
  rw [feR_eq_lam_add F par' γ e r cd _ cn y j₀ hpers hu hv]
  ring

end Row

end QCTab
