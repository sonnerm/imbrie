import imbrie.QALocalRead
import imbrie.QALocalRun
import imbrie.QAProtectedRead

/-! # Only the price of tested local motion remains after removing a protected shift -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel

namespace QAProtected.Local
variable {L : ℕ}

def Cost (T : QUNv.TwoRun L) (H : Finset (Fin L)) (N : ℕ) (V : ℕ → Finset (Fin L))
    (i : ℕ) (b : ℝ) : Prop :=
  ∃ (M : ℕ → ℝ) (Ψ : QAExcess.Frames T), (∀ j, i ≤ j → j < N → LocalMatches T j (V j) (M j)) ∧
    amount T H N V i M Ψ N ≤ b

variable {T : QUNv.TwoRun L} {H S : Finset (Fin L)} {N i : ℕ} {V : ℕ → Finset (Fin L)}
    {D : Op L} {A b : ℝ}

theorem finish (ok : T.OK N) (h : Safe T S i N) (r : Region T H N V)
    (hx : Physical (T.rA N).Y) (hy : Physical (T.rB N).Y) (hi : i ≤ N)
    (ha : At T H N V i S D A) (hp : Cost T H N V i b)
    (u v : Config L) (huv : ∀ z, z ∉ H → u z = v z) :
    |(QABalance.energy (T.rB N).Y.st u v - QABalance.energy (T.rA N).Y.st u v) - QUCore.dd D u v| ≤ 2 * (A + b) := by
  obtain ⟨M, Ψ, hm, hb⟩ := hp
  obtain ⟨_, he⟩ := run ok h r hi ha hm Ψ
  exact (read hx hy (fun j h => ⟨r.last j h,fun _ => h⟩) he u v huv).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) zero_le_two)

theorem cancel (ok : T.OK N) (h : Safe T S i N) (r : Region T H N V)
    (hx : ∀ j, j ≤ N → Physical (T.rA j).Y) (hy : ∀ j, j ≤ N → Physical (T.rB j).Y)
    (hi : i ≤ N) (ha : QAProtected.At T i S D 0) (hp : Cost T H N V i (b / 2))
    (u v w : Config L) (huv : ∀ z, z ∉ H → u z = v z) (he : ∀ z ∈ S, v z = w z) :
    |(QABalance.energy (T.rB N).Y.st u v - QABalance.energy (T.rB i).Y.st u w) -
      (QABalance.energy (T.rA N).Y.st u v - QABalance.energy (T.rA i).Y.st u w)| ≤ b := by
  have ht := QAProtected.read _ _ u w ha.bounds.2
  have hd := CrowdedRun.diagonal_reads ha.bounds.1.supp v w he
  obtain ⟨E,h0⟩ := ha
  have hi' : At T H N V i S D 0 := ⟨E, at_zero (hx i hi) (hy i hi) h0 _⟩
  have hn := finish ok h r (hx N le_rfl) (hy N le_rfl) hi hi' hp u v huv
  rw [QUCore.dd, hd] at hn
  have hb := (abs_sub _ _).trans (add_le_add hn ht)
  refine le_trans (le_of_eq (congrArg abs ?_)) (hb.trans_eq (by ring))
  ring

end QAProtected.Local
