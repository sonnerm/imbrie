import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QFEtStmt
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4C
import imbrie.QRS4CInv
import imbrie.QRS4CUniq
import imbrie.QUNearDef
import imbrie.QUO2aRun

/-! # QFEtCore · round four, Type I end: the core table at the row's clock

QA workflow, lead `engtyi`, worker task `coretab`. New file. Proves the two lemmas of `QFEtStmt` §4
(`CoreAtStmt`, `CoreDefCanonStmt`) and the consumer check `coreAtS_of` (`CoreAtStmt` gives
`QFEtEng.CoreAtS`).

* `HasTabK`: kind-only version of `QCPers.HasTab` (a table atom of core `K`, no operator); persistence copied
  from `QCPers.hasTab_cpassC / hasTab_outR / hasTab_wRunR`, new table from `QRS4C.outR_kind_inr` (any mode).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS QPRun

namespace QFEtCore
open QPT1Price QPRLT1 QUO2aRun I1OpStep I1OpRun I1WRun QUNear QRD8 ImbrieModel.SLPolar QRS4C

variable {L : ℕ}

/-- The state has a table atom of core `K` (kind only). -/
def HasTabK (X : State L) (K : Finset (Fin L)) : Prop :=
  ∃ j : X.aIdx, ∃ ρ, (X.atom j).kind = .table K ρ

theorem hasTabK_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) {K : Finset (Fin L)} (h : HasTabK Y.st K) :
    HasTabK (PX.FC.cpassC P Y π lng).st K := by
  obtain ⟨j, ρ, hk⟩ := h
  exact ⟨.inl j, ρ, hk⟩

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

theorem hasTabK_outR (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) {K : Finset (Fin L)}
    (h : HasTabK Z.st K) (hdis : ∀ τ : TIx L bs, Disjoint K (clip L (tB τ))) :
    HasTabK (outR (stepDataT P Z R' bs t) cn).st K := by
  obtain ⟨j, ρ, hk⟩ := h
  have hex : ¬ ∃ τ : TIx L bs, AsgAtom Z (tB τ) j := by
    rintro ⟨τ, hτ⟩
    rw [QCPers.asgAtom_table hk] at hτ
    exact (Finset.not_disjoint_iff_nonempty_inter.2 hτ) (hdis τ)
  have hna : (stepDataT P Z R' bs t).asgA j = none := by
    show (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) = none
    simp only [hex, ↓reduceDIte]
  exact ⟨.inl ⟨j, hna⟩, ρ, hk⟩

theorem hasTabK_new (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) (τ : (stepDataT P Z R' bs t).tIdx) :
    HasTabK (outR (stepDataT P Z R' bs t) cn).st (clip L (tB τ)) :=
  ⟨.inr τ, _, outR_kind_inr P Z R' bs t cn τ⟩

end Step

section Run
variable (par : I1FRun.Params) (W : WPar)

theorem hasTabK_wRunR (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) {K : Finset (Fin L)} (k : ℕ)
    (hk : HasTabK (wRunR par W R cn ω o Y0 F0 H (k + 1)).Y.st K) :
    ∀ N, k + 1 ≤ N →
      (∀ k', k < k' → k' < N → ∀ b ∈ birthsAt H k', Disjoint K (clip L b.2.1)) →
      HasTabK (wRunR par W R cn ω o Y0 F0 H N).Y.st K := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro _; exact hk
  | succ N hN ih =>
    intro hlast
    have ih' := ih fun k' h1 h2 b hb => hlast k' h1 (Nat.lt_succ_of_lt h2) b hb
    rw [wRunR_succ]
    exact hasTabK_outR W.P _ _ _ _ _
      (hasTabK_cpassC W.P _ _ _ ih')
      (fun τ => hlast N (Nat.lt_of_succ_le hN) (Nat.lt_succ_self N) _ (List.get_mem _ τ.1))

end Run

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The core table persists to the row's clock** (kind only, any table mode). -/
theorem hasTabK_runR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k N : ℕ) (hkN : k < N)
    (τ : TIx L (birthsAt (decH r.1) k))
    (hlast : ∀ k', k < k' → k' < N → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ)) (clip L b.2.1)) :
    HasTabK (runR F par' γ L e r R cn x N).Y.st (clip L (tB τ)) :=
  hasTabK_wRunR par' _ R cn _ 0 _ _ _ k
    (hasTabK_new _ _ _ _ _ (fun τ' => cn k ((birthsAt (decH r.1) k).get τ'.1)) τ) N hkN hlast

end Row

/-- **(1) The core table at the row's clock, any table mode.** [Lean] -/
theorem coreAt : QFEtStmt.CoreAtStmt := by
  intro F par' γ L e r cn z p k hk τ₀ hlast
  obtain ⟨j₀, ρ, hkind⟩ := hasTabK_runR F par' γ L e r (frzProv p) cn z k (jOf F.par e) hk τ₀ hlast
  exact ⟨j₀, tabOf_of_kind hkind⟩

/-- **(2) The core defect vanishes at a canonical core.** [Lean] -/
theorem coreDefCanon : QFEtStmt.CoreDefCanonStmt := by
  intro F par' γ L e r T D S Rx cn k hk τ₀ S' h₀ hlast hQ hS huv hbs x hx u hu hux E j₀ hj₀
  obtain ⟨hsx, hKx⟩ := hbs x hx u hu hux x (Or.inl rfl)
  obtain ⟨hsy, hKy⟩ := hbs x hx u hu hux (dil S u x) (Or.inr rfl)
  obtain ⟨j₁, ht1, -, hd1⟩ := coreTab_frz_core F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x) hk τ₀ 0
    h₀ hlast hsx hKx hQ hS huv
  obtain ⟨j₂, ht2, -, hd2⟩ := coreTab_frz_core F par' γ L e r cn (dil S u x)
    (piM F par' γ L e r T Rx cn x x) hk τ₀ 0 h₀ hlast hsy hKy hQ hS huv
  have hu1 : TabUniq (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) (clip L (tB τ₀)) j₁ :=
    tabUniq_stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x) hk τ₀ hlast hsx j₁ ht1
  have hu2 : TabUniq (stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x))
      (clip L (tB τ₀)) j₂ :=
    tabUniq_stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x) hk τ₀ hlast hsy j₂ ht2
  have hj : j₀ = j₁ := hu1 j₀ hj₀
  have hea : eaU E j₀ = j₂ := eaU_coreTab E (clip L (tB τ₀)) hj₀ hu2
  rw [hea, hd2, hj, hd1]
  simp

/-- **(3) Consumer check**: `CoreAtStmt` gives `QFEtEng.CoreAtS` (at `z = x`, `p = piM … x x`). [Lean] -/
theorem coreAtS_of {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (r : RowKey)
    (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) {k : ℕ} (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1)) :
    QFEtEng.CoreAtS F par' γ L e r T D S Rx cn τ₀ :=
  fun x _ _ _ _ => coreAt F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x) hk τ₀ hlast

end QFEtCore
