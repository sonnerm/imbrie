import imbrie.QALocalPay
import imbrie.QALocalStep
import imbrie.QAProtectedRun
import imbrie.QAExcessRow

/-! # Propagation through nested regions, with the last guard tested against the changed spins -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS

namespace QAProtected.Local
variable {L : ℕ}

def pay (H : Finset (Fin L)) (N : ℕ) (V : ℕ → Finset (Fin L)) (j : ℕ)
    (B : Finset (Fin L)) : Prop :=
  B ⊆ V j ∧ (j = N → (B ∩ H).Nonempty)

def need (H : Finset (Fin L)) (N : ℕ) (V : ℕ → Finset (Fin L)) (j : ℕ) :=
  if j + 1 = N then H else V (j+1)

structure Region (T : QUNv.TwoRun L) (H : Finset (Fin L)) (N : ℕ) (V : ℕ → Finset (Fin L)) : Prop where
  inside : ∀ j < N, H ⊆ V j
  nested : ∀ j < N, V (j+1) ⊆ V j
  guard : ∀ j < N, QUSv.GuardSepZ T.W.P (T.zA j) (T.bs j) (V j)
  cell : ∀ j < N, ∀ τ : I1OpStep.TIx L (T.bs j),
    (I1OpStep.sPart L (T.reg j)).cell (I1OpStep.sCell (T.reg j) (T.bs j) τ) =
      clip L (I1VCompose.tS τ)
  last : ∀ i, (I1RLDefs.aSupp (T.rA N).Y i ∩ H).Nonempty → I1RLDefs.aSupp (T.rA N).Y i ⊆ V N

def At (T : QUNv.TwoRun L) (H : Finset (Fin L)) (N : ℕ) (V : ℕ → Finset (Fin L))
    (j : ℕ) (S : Finset (Fin L)) (D : Op L) (A : ℝ) : Prop :=
  ∃ E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y, Covers H (pay H N V j) S D A E

def amount (T : QUNv.TwoRun L) (H : Finset (Fin L)) (N : ℕ) (V : ℕ → Finset (Fin L))
    (i : ℕ) (M : ℕ → ℝ) (Ψ : QAExcess.Frames T) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico i n, (M j + localBill T Ψ j (need H N V j))

variable {T : QUNv.TwoRun L} {H S : Finset (Fin L)} {N i j : ℕ} {V : ℕ → Finset (Fin L)}
    {D : Op L} {A : ℝ} {M : ℕ → ℝ}

theorem early (hj : j < N) : pay H N V j = (· ⊆ V j) := by
  funext B
  simp only [pay, Nat.ne_of_lt hj, false_implies, and_true]

theorem next (ok : T.OK N) (h : Safe T S i N) (r : Region T H N V) (hij : i ≤ j) (hj : j < N)
    (ha : At T H N V j S D A) {m : ℝ} (hm : LocalMatches T j (V j) m) (Ψ : QAExcess.Frames T) :
    At T H N V (j+1) S D (A + m + localBill T Ψ j (need H N V j)) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨o, ho⟩ := hm
  rw [early hj] at ha
  let C := QUNv.TwoRun.ctx ok j hj (QAExcess.rematch a o)
  have hw := weak C (T.πA j) (T.πB j) (ha.rematch o) (h.diag j hj) (M := m) ho
  have hit : ∀ B, pay H N V (j+1) B → B.Nonempty → (B ∩ need H N V j).Nonempty := by
    intro B hb hn
    unfold need
    split
    · exact hb.2 (by assumption)
    · obtain ⟨z,hz⟩ := hn
      exact ⟨z,Finset.mem_inter.mpr ⟨hz,hb.1 hz⟩⟩
  have hb := strong T.hm _ (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) (T.tB j)
    (r.guard j hj) (r.cell j hj) (r.inside j hj)
    (fun _ (hB : pay H N V (j+1) _) => hB.1.trans (r.nested j hj)) hit
    hw (h.clear j hij hj) (h.first j hj) (h.second j hj) (Ψ j)
  have key : ∀ RB : PP.Reg, RB = T.reg j →
      ∃ e : I1RLDefs.LocIso (QUNear.UL L) (T.rA (j+1)).Y
        (QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) RB (T.bs j) (T.tB j)) (T.cnj j)),
          Covers H (pay H N V (j+1)) S D (A + m + localBill T Ψ j (need H N V j)) e := by
    rintro _ rfl
    change ∃ e : I1RLDefs.LocIso (QUNear.UL L)
        (QUO2aRun.outR (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) (T.cnj j))
        (QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tB j)) (T.cnj j)),
          Covers H (pay H N V (j+1)) S D (A + m + localBill T Ψ j (need H N V j)) e
    rw [h.modes j hj]
    exact ⟨_, hb⟩
  exact key _ (QAExcess.reg_eq ok h.start hj.le)

theorem run (ok : T.OK N) (h : Safe T S i N) (r : Region T H N V) (hi : i ≤ N)
    (ha : At T H N V i S D A) (hm : ∀ j, i ≤ j → j < N → LocalMatches T j (V j) (M j))
    (Ψ : QAExcess.Frames T) : At T H N V N S D (A + amount T H N V i M Ψ N) := by
  suffices ∀ j, i ≤ j → j ≤ N → At T H N V j S D (A + amount T H N V i M Ψ j) from this N hi le_rfl
  intro j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro _
    simpa only [amount, Finset.Ico_self, Finset.sum_empty, add_zero] using ha
  | succ j hij ih =>
    intro hj
    have he : amount T H N V i M Ψ (j+1) =
        amount T H N V i M Ψ j + M j + localBill T Ψ j (need H N V j) := by
      unfold amount
      rw [Finset.sum_Ico_succ_top hij]
      abel
    rw [he, ← add_assoc, ← add_assoc]
    exact next ok h r hij hj (ih (Nat.le_of_succ_le hj)) (hm j hij hj) Ψ

end QAProtected.Local
