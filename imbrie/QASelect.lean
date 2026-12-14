import imbrie.QAChoose
import imbrie.QARadial
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUGCbStmt

/-! # Free and final-core alternatives in the actual row history -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS QPT1Price QPRLT1 QPRLK I1OpStep I1OpRun QUGCbStmt

namespace QAChoose

variable {L : ℕ} {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ} {r : RowKey''}
  {par' : I1FRun.Params}

/-- The chain depends on the sample, but the choice uses the history only. -/
def chain {x : coords e → ℝ} (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x) :
    Chain (decH r.1.1) (jOf F.par e) :=
  let W := QPT1Def.WT F par' γ (ofBox e x)
  let X := FC.wRunC par' W (F.D L) (ofBox e x) 0
    (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L))
    I1Geom.reg0 (decH r.1.1)
  ⟨fun j => (X j).F, fun j hj => (h.clock j hj).reg,
    fun j _ => ⟨cfg W.par (X j).Y.st.k, rfl⟩⟩

def Free (J : ℕ) (r : RowKey'') (d : Fin L) : Prop :=
  d ∈ chg r.1 ∧ Clear (decH r.1.1) J d

structure Selected (J : ℕ) (r : RowKey'') (k : ℕ)
    (τ : TIx L (birthsAt (decH r.1.1) k)) : Prop where
  lt : k < J
  meets : ∃ d ∈ chg r.1, d ∈ clip L (tB τ)
  covered : ∀ z : Fin L, z ∈ chg r.1 → ∃ j, k ≤ j ∧ Final (decH r.1.1) J z j
  last : ∀ j, k < j → j < J → ∀ q : PP.Iv × PP.Iv × PP.Iv, q ∈ birthsAt (decH r.1.1) j →
    ¬ (I1VCompose.tS τ).Meets q.2.1
  inside : ∀ z : Fin L, z ∈ chg r.1 → z ∈ clip L (I1VCompose.tS τ) → z ∈ clip L (tB τ)

theorem select (hr : (QPD4.rowBaseC'' F par' γ L e n r).Nonempty)
    (A : Chain (decH r.1.1) (jOf F.par e)) :
    (∃ d : Fin L, Free (jOf F.par e) r d) ∨
    ∃ k, ∃ τ : TIx L (birthsAt (decH r.1.1) k), Selected (jOf F.par e) r k τ := by
  obtain ⟨d, hd⟩ := Function.ne_iff.mp (QARadial.distinct hr)
  have hn : (chg r.1 : Finset (Fin L)).Nonempty :=
    ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  rcases choose (decH r.1.1) (jOf F.par e) _ hn with ha | ⟨k, ⟨y, hy, hf⟩, hall⟩
  · exact Or.inl ha
  obtain ⟨τ, hτ⟩ := hf.2.1
  refine Or.inr ⟨k, τ, hf.1, ⟨y, hy, hτ⟩, hall,
    fun _ hj hJ _ hq => protected_guard A hf τ hτ hj hJ hq, ?_⟩
  intro z hz hs
  obtain ⟨j, hj, h⟩ := hall z hz
  exact changes_inside A hf τ hτ hj h hs

end QAChoose
