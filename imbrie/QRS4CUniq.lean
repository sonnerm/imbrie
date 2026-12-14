import imbrie.QRS4CInv
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.I1ZDefs
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QUCoreRest
import imbrie.QUCoreRow
import imbrie.QUCoreStep
import imbrie.QUNearDef
import imbrie.QUO2aRun

/-! # QRS4CUniq · `TabUniq` at the all-frozen row state, and W4's two-point half

Work order `imbrie/QRS4C_workorder.md` W4, log `imbrie/QR_S4C_log.md` (section "TabUniq / W4 two-point"). New file.

**§1 `tabUniq_wRunR`.** Pairwise uniqueness of the table atoms of a core `K` (nonempty) along the provider run:
a pass keeps the old atoms and adds only `.pos` atoms; a strong step keeps unassigned atoms (kind unchanged)
and adds tables `.table (clip L B_τ) _`. At the core's own step every old table of core `K = clip L B_τ₀` is
assigned (`asgAtom_table`) and two new tables of the same core are the same birth (same `sCell`, `cell_inj` of
`BirthSep`); at later steps (`hlast`) no new table has core `K`.
**§2 `tabUniq_stF`**: `TabUniq (stF …) (clip L (tB τ₀)) j₀` for any table atom `j₀` of that core (from `hs`).
**§3 `sampTR_core_clauses`**: with an atom bijection `ea` mapping `j₀(x)` to the state-`y` table (e.g. `eaU E`
via `eaU_coreTab`), clauses 3–4 of `SampTR`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS QPRun

namespace QRS4C
open QPT1Price QPRLT1 QUO2aRun I1OpStep I1OpRun I1WRun QUCore I1RLDefs QUNear I1ZDefs

section Gen
variable {L : ℕ}

/-- Pairwise uniqueness of the table atoms of core `K`. -/
def TabUniq2 (X : State L) (K : Finset (Fin L)) : Prop :=
  ∀ j j', TabOf (X.atom j) K → TabOf (X.atom j') K → j = j'

theorem tabOf_table_iff {n : ℕ} {d : Atom L n} {K K' : Finset (Fin L)} {ρ : ℝ}
    (h : d.kind = .table K' ρ) : TabOf d K ↔ K' = K := by
  unfold TabOf; rw [h]; simp [eraseρ]

theorem not_tabOf_pos {n : ℕ} {d : Atom L n} {K : Finset (Fin L)} {p : ℕ} {x : Fin L} {α : ℝ}
    {I0 : Finset (Fin L)} (h : d.kind = .pos p x α I0) : ¬ TabOf d K := by
  unfold TabOf; rw [h]; simp [eraseρ]

theorem tabOf_kind {n : ℕ} {d : Atom L n} {K : Finset (Fin L)} (h : TabOf d K) :
    ∃ ρ, d.kind = .table K ρ := by
  unfold TabOf at h
  cases hk : d.kind with
  | bare b => rw [hk] at h; simp [eraseρ] at h
  | pos p x α I0 => rw [hk] at h; simp [eraseρ] at h
  | table K' ρ => rw [hk] at h; simp [eraseρ] at h; exact ⟨ρ, by rw [h]⟩

theorem tabOf_rebook {Pt Q : Partition L} (d : Atom L Pt.n) (K : Finset (Fin L)) :
    TabOf (d.rebook Pt Q) K ↔ TabOf d K := Iff.rfl

/-- The pass keeps pairwise uniqueness (old atoms verbatim; new atoms are `.pos`). -/
theorem tabUniq2_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) {K : Finset (Fin L)} (h : TabUniq2 Y.st K) :
    TabUniq2 (PX.FC.cpassC P Y π lng).st K := by
  intro j j' hj hj'
  rcases j with j | i <;> rcases j' with j' | i'
  · exact congrArg _ (h j j' hj hj')
  · exact absurd hj' (not_tabOf_pos (by rfl))
  · exact absurd hj (not_tabOf_pos (by rfl))
  · exact absurd hj (not_tabOf_pos (by rfl))

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : (stepDataT P Z R' bs t).tIdx → Bool)

theorem outR_kind_inr (τ : (stepDataT P Z R' bs t).tIdx) :
    ((outR (stepDataT P Z R' bs t) cn).st.atom (.inr τ)).kind =
      .table (clip L (tB τ)) ((stepDataT P Z R' bs t).rho τ) := by
  change (outAtom (stepDataT P Z R' bs t) cn (.inr τ)).kind = _
  unfold outAtom
  dsimp only
  cases cn τ <;> rfl

theorem outR_kind_inl (j : {j // (stepDataT P Z R' bs t).asgA j = none}) :
    ((outR (stepDataT P Z R' bs t) cn).st.atom (.inl j)).kind = (Z.st.atom j.1).kind := rfl

/-- **A later step** (no birth meets `K`): pairwise uniqueness persists. -/
theorem tabUniq2_outR {K : Finset (Fin L)} (hK : K.Nonempty) (h : TabUniq2 Z.st K)
    (hdis : ∀ τ : TIx L bs, Disjoint K (clip L (tB τ))) :
    TabUniq2 (outR (stepDataT P Z R' bs t) cn).st K := by
  have hnt : ∀ τ : TIx L bs, ¬ TabOf ((outR (stepDataT P Z R' bs t) cn).st.atom (.inr τ)) K := by
    intro τ hτ
    rw [tabOf_table_iff (outR_kind_inr P Z R' bs t cn τ)] at hτ
    have := hdis τ
    rw [← hτ] at this hK
    exact (Finset.nonempty_iff_ne_empty.1 hK) (Finset.disjoint_self_iff_empty _ |>.1 this)
  intro j j' hj hj'
  rcases j with j | τ
  · rcases j' with j' | τ'
    · exact congrArg _ (Subtype.ext (h j.1 j'.1 hj hj'))
    · exact absurd hj' (hnt τ')
  · exact absurd hj (hnt τ)

/-- **The core's own step**: `K = clip L B_τ₀`; every old table of core `K` is assigned, two new tables of
core `K` are one birth. -/
theorem tabUniq2_outR_core (hs : I1VFrame.BirthSep P Z R' bs) (τ₀ : TIx L bs) :
    TabUniq2 (outR (stepDataT P Z R' bs t) cn).st (clip L (tB τ₀)) := by
  have hnl : ∀ j : {j // (stepDataT P Z R' bs t).asgA j = none},
      ¬ TabOf ((outR (stepDataT P Z R' bs t) cn).st.atom (.inl j)) (clip L (tB τ₀)) := by
    intro j hj
    obtain ⟨j, hna⟩ := j
    have hk : ∃ ρ, (Z.st.atom j).kind = .table (clip L (tB τ₀)) ρ := tabOf_kind hj
    obtain ⟨ρ, hρ⟩ := hk
    have hex : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j :=
      ⟨τ₀, (QCPers.asgAtom_table hρ).2 (by
        show (clip L (tB τ₀) ∩ clip L (tB τ₀)).Nonempty
        rw [Finset.inter_self]; exact τ₀.2)⟩
    have : (stepDataT P Z R' bs t).asgA j ≠ none := by
      show (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) ≠ none
      simp only [hex, ↓reduceDIte]
      simp
    exact this hna
  intro j j' hj hj'
  rcases j with j | τ
  · exact absurd hj (hnl j)
  · rcases j' with j' | τ'
    · exact absurd hj' (hnl j')
    · rw [tabOf_table_iff (outR_kind_inr P Z R' bs t cn τ)] at hj
      rw [tabOf_table_iff (outR_kind_inr P Z R' bs t cn τ')] at hj'
      have hc : clip L (tB τ) = clip L (tB τ') := hj.trans hj'.symm
      refine congrArg _ (hs.cell_inj τ τ' ?_)
      unfold sCell
      have hm : (clip L (tB τ)).min' τ.2 = (clip L (tB τ')).min' τ'.2 := by
        have h1 : (clip L (tB τ)).min' τ.2 ∈ clip L (tB τ') := by
          rw [← hc]; exact Finset.min'_mem _ _
        have h2 : (clip L (tB τ')).min' τ'.2 ∈ clip L (tB τ) := by
          rw [hc]; exact Finset.min'_mem _ _
        exact le_antisymm (Finset.le_min' _ _ _ fun y hy => Finset.min'_le _ _ (by rw [hc]; exact hy))
          (Finset.le_min' _ _ _ fun y hy => Finset.min'_le _ _ (by rw [← hc]; exact hy))
      rw [hm]

end Step
end Gen

/-! ## Along the run -/

section Run
variable {L : ℕ} (par : I1FRun.Params) (W : WPar)

/-- **Pairwise uniqueness persists along the provider run copy** (no later birth meets `K`). -/
theorem tabUniq2_wRunR (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) {K : Finset (Fin L)} (hK : K.Nonempty) (k : ℕ)
    (hk : TabUniq2 (wRunR par W R cn ω o Y0 F0 H (k + 1)).Y.st K) :
    ∀ N, k + 1 ≤ N →
      (∀ k', k < k' → k' < N → ∀ b ∈ birthsAt H k', Disjoint K (clip L b.2.1)) →
      TabUniq2 (wRunR par W R cn ω o Y0 F0 H N).Y.st K := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro _; exact hk
  | succ N hN ih =>
    intro hlast
    have ih' := ih fun k' h1 h2 b hb => hlast k' h1 (Nat.lt_succ_of_lt h2) b hb
    rw [wRunR_succ]
    exact tabUniq2_outR W.P _ _ _ _ _ hK (tabUniq2_cpassC W.P _ _ _ ih')
      (fun τ => hlast N (Nat.lt_of_succ_le hN) (Nat.lt_succ_self N) _ (List.get_mem _ τ.1))

end Run

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **Pairwise uniqueness of the table atoms of the core `clip L (tB τ₀)` at the row state** (clock `N > k`),
given (BS) at the core's step and `hlast`. -/
theorem tabUniq2_runR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ} (N : ℕ) (hkN : k < N)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k)
      (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k))
    (hlast : ∀ k', k < k' → k' < N → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1)) :
    TabUniq2 (runR F par' γ L e r R cn x N).Y.st (clip L (tB τ₀)) :=
  tabUniq2_wRunR par' _ R cn _ 0 _ _ _ τ₀.2 k
    (tabUniq2_outR_core _ _ _ _ _ _ hs τ₀) N hkN hlast

/-- **`TabUniq` at the all-frozen row state**, at any table atom `j₀` of the core `clip L (tB τ₀)`. Generic
in `F`; hypotheses: (BS) at the core's step and `hlast` (the same as `coreTab_frz`). -/
theorem tabUniq_stF (cn : TabMode) (z : coords e → ℝ) (p : Bix → unitaryGroup (Config L) ℂ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r (frzProv p) cn z k)
      (regC F par' γ L e r (frzProv p) cn z k) (birthsAt (decH r.1) k))
    (j₀ : (stF F par' γ L e r cn z p).aIdx) (h₀ : TabOf ((stF F par' γ L e r cn z p).atom j₀)
      (clip L (tB τ₀))) :
    TabUniq (stF F par' γ L e r cn z p) (clip L (tB τ₀)) j₀ := fun j hj =>
  tabUniq2_runR F par' γ L e r (frzProv p) cn z _ hk τ₀ hs hlast j j₀ hj h₀

/-- **`coreTab_frz` with the core recorded**: the table atom `j₀` is `TabOf` the core `clip L (tB τ₀)`
(same proof as `coreTab_frz`, keeping the kind). -/
theorem coreTab_frz_core (cn : TabMode) (z : coords e → ℝ) (p : Bix → unitaryGroup (Config L) ℂ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r (frzProv p) cn z k)
      (regC F par' γ L e r (frzProv p) cn z k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e z))
      (QCRem.zR F par' γ L e r (frzProv p) cn z k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i) :
    ∃ j₀ : (stF F par' γ L e r cn z p).aIdx, TabOf ((stF F par' γ L e r cn z p).atom j₀) (clip L (tB τ₀)) ∧
      ¬ HighPos (stF F par' γ L e r cn z p) m j₀ ∧
      dd ((stF F par' γ L e r cn z p).atom j₀).op (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv p) cn z k τ₀ := by
  obtain ⟨j₀, hop, ρ, hkind⟩ := QCPers.hasTab_runR F par' γ L e r (frzProv p) cn z k (jOf F.par e) hk τ₀ h₀
    hlast
  have hA : (gC F par' γ L e r (frzProv p) cn z k).Atab τ₀ =
      birthOp (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r (frzProv p) cn z k) (tC τ₀) (tB τ₀) :=
    QCPers.atabT_eq _ _ _ _ (F.D L) _ hs τ₀
  have hop' : ((stF F par' γ L e r cn z p).atom j₀).op =
      canonTab (clip L (tB τ₀)) (birthOp (F.Pr γ (ofBox e z))
        (QCRem.zR F par' γ L e r (frzProv p) cn z k) (tC τ₀) (tB τ₀)) := by
    rw [← hA]
    exact hop
  have htab : ((stF F par' γ L e r cn z p).atom j₀).IsTable := ⟨_, ρ, hkind⟩
  refine ⟨j₀, tabOf_of_kind hkind, fun hp => QPD8c.not_table_of_highPos hp htab, ?_⟩
  rw [hop', dd_canonTab, lamD_eq_tabΛ F par' γ L e r (frzProv p) cn z τ₀ hK hQ hS (fun i _ hi => huv i hi)]

/-- **W4, two-point half.** For a correspondence `E` between the all-frozen row states at `x` and at `y`
(same frames `p`, same table modes), the core table `j₀(x)` of `coreTab_frz` is carried by `eaU E` to a
table atom reading `lamD` at `y`. Hypotheses are those of `coreTab_frz` at each of the two points. This is
clauses 3–4 of `SampTR` for `ea := eaU E`. -/
theorem coreTab_two (cn : TabMode) (x y : coords e → ℝ) (p : Bix → unitaryGroup (Config L) ℂ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hsx : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r (frzProv p) cn x k)
      (regC F par' γ L e r (frzProv p) cn x k) (birthsAt (decH r.1) k))
    (hsy : I1VFrame.BirthSep (F.Pr γ (ofBox e y)) (QCRem.zR F par' γ L e r (frzProv p) cn y k)
      (regC F par' γ L e r (frzProv p) cn y k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hKx : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r (frzProv p) cn x k) (tC τ₀) (tB τ₀)))
    (hKy : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e y))
      (QCRem.zR F par' γ L e r (frzProv p) cn y k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (E : LocIso (UL L) (runR F par' γ L e r (frzProv p) cn x (jOf F.par e)).Y
      (runR F par' γ L e r (frzProv p) cn y (jOf F.par e)).Y) :
    ∃ j₀ : (stF F par' γ L e r cn x p).aIdx,
      ¬ HighPos (stF F par' γ L e r cn x p) m j₀ ∧
      dd ((stF F par' γ L e r cn x p).atom j₀).op (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv p) cn x k τ₀ ∧
      dd ((stF F par' γ L e r cn y p).atom (eaU E j₀)).op (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv p) cn y k τ₀ := by
  obtain ⟨j₀, ht, hnh, hd⟩ :=
    coreTab_frz_core F par' γ L e r cn x p hk τ₀ m h₀ hlast hsx hKx hQ hS huv
  obtain ⟨j₀', ht', -, hd'⟩ :=
    coreTab_frz_core F par' γ L e r cn y p hk τ₀ m h₀ hlast hsy hKy hQ hS huv
  have hu : TabUniq (stF F par' γ L e r cn y p) (clip L (tB τ₀)) j₀' :=
    tabUniq_stF F par' γ L e r cn y p hk τ₀ hlast hsy j₀' ht'
  have hea : eaU E j₀ = j₀' := eaU_coreTab E (clip L (tB τ₀)) ht hu
  refine ⟨j₀, hnh, hd, ?_⟩
  rw [hea]; exact hd'

end Row
end QRS4C
