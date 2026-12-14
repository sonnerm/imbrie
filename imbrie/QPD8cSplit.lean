import imbrie.QUNvRun
import imbrie.QUCoreRest
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QUO2aRun
import imbrie.I1OpStep
import imbrie.I1OpRun

/-! # QPD8cSplit · the core-row split at a lower grade floor (D8, third round)

Log: `QP_D8C_log.md`. The split `QUCore.feR_sub_lam_highPos` writes `FeR − lamD = highPos X a_{K₁}`,
`K₁` the PX clock right after the core's step. Here:

* `tri_mono`, **`highPos_eq_of_tri`**: under `Tri X m`, the read `highPos X m'` at any LOWER floor `m' ≤ m`
  is the same number (the atoms of grade in `[m', m)` are blind). So the floor of the split is not a cost:
  **`feR_sub_lam_highPos_floor`** gives the identity at every `m' ≤ a_{K₁}`, and
  **`feR_sub_lam_highPos_tag`** at the core's own tag `a_{K₀}` (`K₀` the PX clock of the core's pass,
  `K₁ = K₀ + 1`: `clock_zR`).
* `highPosRad_congr`: `QUCore.HighPosRad` reads the floor only through `highPos`, so two floors giving the
  same reads on `D` give the same statement; **`highPosRad_floor_iff`**: under `Tri` at the higher floor on
  `D`, `HighPosRad` at the lower floor IS `HighPosRad` at the higher one.
* **`coreRowRad_of_highPos_tag`**: the consumer directly above (`QUCore.coreRowRad_of_highPos`) instantiated
  with the floor `m₁ x = a_{K₀(x)}` (the core's tag), budget unchanged (`Σ β ≤ ε^{κ_B m}/5`).
* Without `OtherTablesBlind` (the case (ii) of `QCRouteC.classify_routeC`, where `LaterTableItems` is read):
  `tabRest` (the read of the tables other than the core's), **`rest_eq_highPos_add_tabRest`**,
  **`feR_sub_lam_highPos_tabRest`**: `FeR − lamD = highPos X m' + tabRest X j₀` at every `m' ≤ a_{K₁}`;
  `tabRest_eq_zero`: under `OtherTablesBlind` the table part vanishes (the old split is the special case).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QPD8c
open QPT1Price QPRLT1 QPDR ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore

/-! ## 1. The floor of `highPos` under `Tri` -/

section Floor
variable {L : ℕ}

/-- A positive atom is not a table. -/
theorem not_table_of_highPos {X : State L} {m : ℕ} {j : X.aIdx} (h : HighPos X m j) :
    ¬ (X.atom j).IsTable := by
  obtain ⟨p, x, α, I0, hk, -⟩ := h
  rintro ⟨K, ρ, hK⟩
  rw [hK] at hk
  cases hk

/-- `HighPos` is antitone in the floor. -/
theorem highPos_mono {X : State L} {m m' : ℕ} {j : X.aIdx} (h : HighPos X m j) (hm : m' ≤ m) :
    HighPos X m' j := by
  obtain ⟨p, x, α, I0, hk, hp⟩ := h
  exact ⟨p, x, α, I0, hk, hm.trans hp⟩

/-- **`Tri` is antitone in the floor.** -/
theorem tri_mono {X : State L} {m m' : ℕ} {u v : Config L} (h : Tri X m u v) (hm : m' ≤ m) :
    Tri X m' u v := by
  intro j
  rcases h j with h0 | h1 | h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl (highPos_mono h1 hm))
  · exact Or.inr (Or.inr h2)

/-- **Under `Tri X m`, the read of the positive atoms of grade `≥ m'` is the same for every `m' ≤ m`**: an
atom of grade in `[m', m)` is positive, hence not a table, hence blind by `Tri`. -/
theorem highPos_eq_of_tri {X : State L} {m m' : ℕ} {u v : Config L} (h : Tri X m u v) (hm : m' ≤ m) :
    highPos X m' u v = highPos X m u v := by
  unfold highPos
  symm
  refine Finset.sum_subset (fun j hj => ?_) (fun j hj hjn => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, highPos_mono (Finset.mem_filter.1 hj).2 hm⟩
  · have hp' : HighPos X m' j := (Finset.mem_filter.1 hj).2
    have hp : ¬ HighPos X m j := fun hp => hjn (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
    rcases h j with h0 | h1 | h2
    · exact h0
    · exact absurd h1 hp
    · exact absurd h2 (not_table_of_highPos hp')

open scoped Matrix.Norms.L2Operator in
/-- **`QUNv.highPos_sub_le` at a lower floor without paying for it**: under `Tri` at the higher floor `m` in
both states, the two-state modulus of `highPos · m'` (`m' ≤ m`) is bounded by the bounds of the atoms of grade
`≥ m` only (applying `highPos_sub_le` directly at `m'` would also sum the bounds of the blind atoms of grade in
`[m', m)`). -/
theorem highPos_sub_le_floor {Y Y' : GState L} (e : I1RLDefs.LocIso (QUNear.UL L) Y Y')
    {ηa : Y.st.aIdx → ℝ}
    (hA : ∀ j, ‖(Y'.st.atom (QUNear.eaU e j)).op - (Y.st.atom j).op‖ ≤ ηa j) {m m' : ℕ} {u v : Config L}
    (ht : Tri Y.st m u v) (ht' : Tri Y'.st m u v) (hm : m' ≤ m) :
    |highPos Y'.st m' u v - highPos Y.st m' u v| ≤
      2 * ∑ j ∈ Finset.univ.filter (fun j => HighPos Y.st m j), ηa j := by
  rw [highPos_eq_of_tri ht hm, highPos_eq_of_tri ht' hm]
  exact QUNv.highPos_sub_le e hA m u v

end Floor

/-! ## 2. The split without `OtherTablesBlind`: positive atoms plus the other tables -/

section TabRest
variable {L : ℕ}

/-- **The read of the tables other than `j₀`.** -/
def tabRest (X : State L) (j₀ : X.aIdx) (u v : Config L) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ j₀ ∧ (X.atom j).IsTable), dd (X.atom j).op u v

/-- **Under `Tri` (no `OtherTablesBlind`), the read of the atoms other than the core's table is the read of
the positive atoms of grade `≥ m` plus the read of the other tables.** -/
theorem rest_eq_highPos_add_tabRest {X : State L} {m : ℕ} {u v : Config L} {j₀ : X.aIdx}
    (ht : Tri X m u v) (hj₀ : (X.atom j₀).IsTable) :
    ∑ j ∈ Finset.univ.erase j₀, dd (X.atom j).op u v = highPos X m u v + tabRest X j₀ u v := by
  have hL : ∑ j ∈ Finset.univ.erase j₀, dd (X.atom j).op u v =
      ∑ j, if j ≠ j₀ then dd (X.atom j).op u v else 0 := by
    rw [← Finset.sum_filter, Finset.filter_ne']
  rw [hL]
  unfold highPos tabRest
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = j₀
  · subst hj
    have hnp : ¬ HighPos X m j := fun hp => not_table_of_highPos hp hj₀
    simp [hnp]
  · by_cases hp : HighPos X m j
    · have hnt := not_table_of_highPos hp
      simp [hj, hp, hnt]
    · by_cases htab : (X.atom j).IsTable
      · simp [hj, hp, htab]
      · rcases ht j with h0 | h1 | h2
        · simp [hj, hp, htab, h0]
        · exact absurd h1 hp
        · exact absurd h2 htab

/-- Under `OtherTablesBlind` the table part vanishes. -/
theorem tabRest_eq_zero {X : State L} {u v : Config L} {j₀ : X.aIdx}
    (hob : QCDesc.OtherTablesBlind X u v j₀) : tabRest X j₀ u v = 0 := by
  unfold tabRest
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨hne, ht⟩ := (Finset.mem_filter.1 hj).2
  unfold dd
  rw [hob j hne ht, sub_self]

end TabRest

/-! ## 3. Along the copy of a row -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The PX clock right after the core's step is one more than the clock of the core's pass.** -/
theorem clock_zR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ) :
    (runR F par' γ L e r R cn x (k + 1)).Y.st.k = (QCRem.zR F par' γ L e r R cn x k).st.k + 1 := by
  rw [runR_succ_st]
  rfl

/-- **The split at any lower floor** `m' ≤ a_{K₁}`: same hypotheses as `QUCore.feR_sub_lam_highPos`. -/
theorem feR_sub_lam_highPos_floor (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k)
      (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hsupp : QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r R cn x k).st)
    (hmono : Monotone (WT F par' γ (ofBox e x)).P.a)
    (hob : ∀ j₀, QCDesc.OtherTablesBlind (runR F par' γ L e r R cn x (jOf F.par e)).Y.st
      (labL r.2.2.1) (labL r.2.2.2) j₀)
    {m' : ℕ} (hm' : m' ≤ (WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r R cn x (k + 1)).Y.st.k) :
    FeR F par' γ L e r R cn x - lamD F par' γ L e r R cn x k τ₀ =
      highPos (runR F par' γ L e r R cn x (jOf F.par e)).Y.st m' (labL r.2.2.1) (labL r.2.2.2) := by
  rw [feR_sub_lam_highPos F par' γ L e r R cn x hk τ₀ h₀ hlast hs hK hQ hS huv hsupp hmono hob]
  exact (highPos_eq_of_tri (tri_row F par' γ L e r R cn x hk τ₀ hsupp huv hmono) hm').symm

/-- **The split at the core's own tag** `a_{K₀}`, `K₀` the PX clock of the core's pass (the floor
`m = a_{k_P}` that `QPD8b.laterTableItems_wRunF` carries at `F3`). -/
theorem feR_sub_lam_highPos_tag (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k)
      (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hsupp : QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r R cn x k).st)
    (hmono : Monotone (WT F par' γ (ofBox e x)).P.a)
    (hob : ∀ j₀, QCDesc.OtherTablesBlind (runR F par' γ L e r R cn x (jOf F.par e)).Y.st
      (labL r.2.2.1) (labL r.2.2.2) j₀) :
    FeR F par' γ L e r R cn x - lamD F par' γ L e r R cn x k τ₀ =
      highPos (runR F par' γ L e r R cn x (jOf F.par e)).Y.st
        ((WT F par' γ (ofBox e x)).P.a (QCRem.zR F par' γ L e r R cn x k).st.k)
        (labL r.2.2.1) (labL r.2.2.2) :=
  feR_sub_lam_highPos_floor F par' γ L e r R cn x hk τ₀ h₀ hlast hs hK hQ hS huv hsupp hmono hob
    (by rw [clock_zR]; exact hmono (Nat.le_succ _))

/-- **The split without `OtherTablesBlind`, at any floor `m' ≤ a_{K₁}`**: `FeR − lamD` is the read of the
positive atoms of grade `≥ m'` plus the read of the tables other than the core's (`tabRest`): the term where
case (ii) of `QCRouteC.classify_routeC` and `LaterTableItems` live. -/
theorem feR_sub_lam_highPos_tabRest (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k)
      (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hsupp : QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r R cn x k).st)
    (hmono : Monotone (WT F par' γ (ofBox e x)).P.a)
    {m' : ℕ} (hm' : m' ≤ (WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r R cn x (k + 1)).Y.st.k) :
    ∃ j₀, ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j₀).IsTable ∧
      FeR F par' γ L e r R cn x - lamD F par' γ L e r R cn x k τ₀ =
        highPos (runR F par' γ L e r R cn x (jOf F.par e)).Y.st m' (labL r.2.2.1) (labL r.2.2.2) +
          tabRest (runR F par' γ L e r R cn x (jOf F.par e)).Y.st j₀ (labL r.2.2.1) (labL r.2.2.2) := by
  obtain ⟨j₀, hop, ρ, hkind⟩ := QCPers.hasTab_runR F par' γ L e r R cn x k (jOf F.par e) hk τ₀ h₀ hlast
  have hA : (gC F par' γ L e r R cn x k).Atab τ₀ =
      birthOp (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀) :=
    QCPers.atabT_eq _ _ _ _ (F.D L) _ hs τ₀
  have hop' : ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j₀).op =
      canonTab (clip L (tB τ₀)) (birthOp (F.Pr γ (ofBox e x))
        (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)) := by
    rw [← hA]
    exact hop
  have ht := tri_mono (tri_row F par' γ L e r R cn x hk τ₀ hsupp huv hmono) hm'
  refine ⟨j₀, ⟨_, ρ, hkind⟩, ?_⟩
  rw [feR_eq_tab_add F par' γ L e r R cn x j₀ hop',
    lamD_eq_tabΛ F par' γ L e r R cn x τ₀ hK hQ hS (fun i _ hi => huv i hi),
    rest_eq_highPos_add_tabRest ht ⟨_, ρ, hkind⟩]
  ring

end Row

/-! ## 4. `HighPosRad` does not see the floor -/

section Rad
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}

/-- `HighPosRad` reads the floor only through `highPos` on `D`. -/
theorem highPosRad_congr {r : RowKey} {D : Set (coords e → ℝ)} {S : Finset (coords e)}
    {Rx : (coords e → ℝ) → Prov L} {cn : TabMode} {m₁ m₂ : (coords e → ℝ) → ℕ} {β : coords e → ℝ}
    (h : ∀ x ∈ D, highPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) (labL r.2.2.1)
        (labL r.2.2.2) =
      highPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₂ x) (labL r.2.2.1)
        (labL r.2.2.2)) :
    HighPosRad F par' γ L e r D S Rx cn m₁ β ↔ HighPosRad F par' γ L e r D S Rx cn m₂ β := by
  constructor
  · intro hr x hx u hu hux
    rw [← h x hx, ← h _ hux]
    exact hr x hx u hu hux
  · intro hr x hx u hu hux
    rw [h x hx, h _ hux]
    exact hr x hx u hu hux

/-- **Under `Tri` at the higher floor on `D`, `HighPosRad` at a lower floor is the same statement.** -/
theorem highPosRad_floor_iff {r : RowKey} {D : Set (coords e → ℝ)} {S : Finset (coords e)}
    {Rx : (coords e → ℝ) → Prov L} {cn : TabMode} {mlo mhi : (coords e → ℝ) → ℕ} {β : coords e → ℝ}
    (ht : ∀ x ∈ D, Tri (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (mhi x) (labL r.2.2.1)
      (labL r.2.2.2))
    (hle : ∀ x ∈ D, mlo x ≤ mhi x) :
    HighPosRad F par' γ L e r D S Rx cn mlo β ↔ HighPosRad F par' γ L e r D S Rx cn mhi β :=
  highPosRad_congr fun x hx => highPos_eq_of_tri (ht x hx) (hle x hx)

/-- **The radial core row of an earlier core at the floor of its own tag** `a_{K₀(x)}`: the consumer
`QUCore.coreRowRad_of_highPos` with `m₁ x := a_{K₀(x)}` and the identity from
`feR_sub_lam_highPos_tag` at every point of `D`. Budget unchanged: `Σ_{c∈S} β_c ≤ ε^{κ_B m}/5`. -/
def coreRowRad_of_highPos_tag {r : RowKey} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 F γ e n D) (Fx : (coords e → ℝ) → ℝ) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) {k : ℕ} (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (β : coords e → ℝ)
    (hF : ∀ x ∈ D, Fx x = FeR F par' γ L e r (Rx x) cn x)
    (hlam : ∀ x ∈ D, eigΛ M.K M.ia M.ib x = lamD F par' γ L e r (Rx x) cn x k τ₀)
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : ∀ x ∈ D, I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r (Rx x) cn x k)
      (regC F par' γ L e r (Rx x) cn x k) (birthsAt (decH r.1) k))
    (S' : (coords e → ℝ) → Finset (Fin L))
    (hK : ∀ x ∈ D, MFI.SupportedOn (S' x) (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r (Rx x) cn x k) (tC τ₀) (tB τ₀)))
    (hQ : ∀ x ∈ D, clip L (tB τ₀) ⊆ S' x)
    (hS : ∀ x ∈ D, S' x ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hsupp : ∀ x ∈ D, QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r (Rx x) cn x k).st)
    (hmono : ∀ x ∈ D, Monotone (WT F par' γ (ofBox e x)).P.a)
    (hob : ∀ x ∈ D, ∀ j₀, QCDesc.OtherTablesBlind
      (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (labL r.2.2.1) (labL r.2.2.2) j₀)
    (hrad : HighPosRad F par' γ L e r D M.S Rx cn
      (fun x => (WT F par' γ (ofBox e x)).P.a (QCRem.zR F par' γ L e r (Rx x) cn x k).st.k) β)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β c)
    (budget : ∑ c ∈ M.S, β c ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * M.m)) :
    QCPair.CoreRowRad F γ e n D Fx :=
  coreRowRad_of_highPos M Fx Rx cn τ₀ _ β hF hlam
    (fun x hx => feR_sub_lam_highPos_tag F par' γ L e r (Rx x) cn x hk τ₀ h₀ hlast (hs x hx)
      (hK x hx) (hQ x hx) (hS x hx) huv (hsupp x hx) (hmono x hx) (hob x hx))
    hrad β_nonneg budget

end Rad

end QPD8c
