import imbrie.FCStart
import imbrie.I1YInvR

/-! # The full inventory through an arbitrary pivot, including the pending seeds -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX.FC I1YInvR

namespace QAJet
variable {L : ℕ}

variable {ι : Type} {R : ι → I1ZRoster.RT L} {B : ℝ}

def Through (R : ι → I1ZRoster.RT L) (B : ℝ) : Prop :=
  ∀ (p : ℕ) (z : ℤ) (s : Finset ι), ∑ i ∈ s, I1YCnt.wz p z (R i) ≤ ENNReal.ofReal (B ^ p)

theorem through_of_embedding (F : I1ZRoster.RFam L) (e : ι ↪ F.idx) (he : ∀ i, R i = F.term (e i))
    (h : ∀ p z, I1YCnt.fm F p z ≤ ENNReal.ofReal (B ^ p)) : Through R B := by
  intro p z s
  refine le_trans ?_ (h p z)
  simp only [he]
  rw [← Finset.sum_map s e (fun k => I1YCnt.wz p z (F.term k))]
  exact ENNReal.sum_le_tsum _

variable (P : PX.Params) (μ : ℤ → Bool) (o : ℤ) (L : ℕ)

theorem pos_through : Through (fun i : I1YDefs.PosIdxY (sOutYm P μ o L) => I1ZDefs.posRT _ i.1) (Dpre P) := by
  let s := sOutYm P μ o L
  let e : I1YDefs.PosIdxY s ↪ Fin s.diagonal.length := ⟨fun i => i.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  refine through_of_embedding (I1ZRoster.RFam.ofList s.diagonal) e (fun _ => rfl) (fun p z => ?_)
  rw [I1YCnt.fm_ofList]
  exact le_trans (le_self_add.trans (le_self_add.trans le_self_add)) (tm_bound P μ o L p z)

theorem ord_through : Through (fun i : I1YDefs.OrdIdxY (sOutYm P μ o L) => I1ZDefs.ordRT _ i.1) (Dpre P) := by
  let s := sOutYm P μ o L
  let e : I1YDefs.OrdIdxY s ↪ (I1ZDefs.ordFamR s).idx := ⟨fun i => i.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  refine through_of_embedding (I1ZDefs.ordFamR s) e (fun _ => rfl) (fun p z => ?_)
  unfold I1ZDefs.ordFamR
  rw [I1YCnt.fm_add, I1YCnt.fm_ofList]
  exact le_trans ((add_le_add le_add_self le_rfl).trans le_self_add) (tm_bound P μ o L p z)

theorem pend_through : Through (fun i : I1YDefs.PendIdxY (sOrigsYm P μ o L) => I1ZDefs.pendRT _ i.1) (Dpre P) := by
  let os := sOrigsYm P μ o L
  let e : I1YDefs.PendIdxY os ↪ (I1YCnt.pendFam os).idx :=
    ⟨fun q => ⟨q.1.1, q.1.2.1⟩, by
      rintro ⟨⟨r, i, hi⟩, hl⟩ ⟨⟨r', i', hi'⟩, hl'⟩ h
      have h1 : r = r' := congrArg Sigma.fst h
      subst h1
      have h2 : i = i' := eq_of_heq (Sigma.ext_iff.mp h).2
      subst h2
      rfl⟩
  refine through_of_embedding (I1YCnt.pendFam os) e (fun _ => rfl) (fun p z => ?_)
  exact le_trans le_add_self (tm_bound P μ o L p z)

end QAJet
