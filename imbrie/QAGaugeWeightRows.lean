import imbrie.QAGaugeWeightLoc
import imbrie.QAGaugeWeightPhysical

/-! # Physical witnesses supply the local weights on every window -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW
namespace QAGauge.Budget

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {Y : GState L} {V : Finset (Fin L)} {ω : Disorder}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

omit [QRPC.Adm Crec] in
theorem before_inventory (hγ : (F₀).InRange γ) (hu : AJGood.UnitBox ω) (hL : 0 < L)
    (V : Finset (Fin L)) {m n : ℕ} (ha : QPConstEx.aT (m+1) ≤ n) :
    Inventory ((F₀).runAt γ ω L m).1.st V (2*n) QPConstEx.CresT (32*QPConstExCI.DsT) := by
  let F := F₀
  let W := F.Pr γ ω
  let Z := (F.runAt γ ω L m).1
  have h := QXFinal.legal_X P.densityBound hγ
  have hG := (QPFacts.run_inv h hu L m).1
  have hc : W.a Z.st.k ≤ 2*n := by
    rw [show Z.st.k = m + 1 from QPKeys.clock F γ ω L m]
    exact ha.trans (by omega)
  have hd (j : ℕ) : W.Dprev j ≤ QPConstExCI.DsT := by
    have hsame : W.Dprev j = (F.P γ).Dprev j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Params.Dprev,Params.Dprev,ih]; rfl
    exact hsame.trans_le (dprev_bound P QUConst.qStar hγ j)
  have hD := QPConstExCI.one_le_DsT
  have hC := QPConstEx.CresT_ge_two
  refine inventory_of hG.wf.j0 hG.hist hL
    (fun j p y α I he => (hG.wf.j4.pos j p y α I he).trans_le hc) ?_ ?_
  · intro y p hp
    refine (hG.wf.j10.Npos y p).trans ?_
    exact (pow_le_pow_left₀ (PX.Dprev_nonneg W _) ((hd _).trans (by linarith : QPConstExCI.DsT ≤ 32 * QPConstExCI.DsT)) _).trans
      ((pow_le_pow_right₀ (by linarith) hp.le).trans
      (le_mul_of_one_le_left (by positivity) (by linarith)))
  intro y p hp
  refine (hG.wf.j10.Nres y p).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (raw_pow_le (PX.Dprev_nonneg W _) (hd _) hD hp.le) (zero_le_two.trans hC)

structure Before (Y : GState L) (V : Finset (Fin L)) (ε : ℝ) (m : ℕ) : Prop where
  atoms : Atoms Y V ε
  positive : Positive Y V ε
  raw : ∀ n, QPConstEx.aT (m+1) ≤ n →
    ∃ Z : GState L, Inventory Z.st V (2*n) QPConstEx.CresT (32*QPConstExCI.DsT) ∧ Nonempty (I1RLDefs.LocIso V Y Z)

structure After (Y : GState L) (V : Finset (Fin L)) (ε : ℝ) : Prop where
  atoms : Atoms Y V ε
  pending : Pending Y V ε

theorem Before.of_witness (hγ : (F₀).InRange γ) (hu : AJGood.UnitBox ω) (m : ℕ) (he : V.Nonempty)
    (hw : ∃ Z : GState L, Z.st = ((F₀).runAt γ ω L m).1.st ∧ Nonempty (I1RLDefs.LocIso V Y Z)) :
    Before Y V ε₀ m := by
  obtain ⟨z,_⟩ := he
  have hL : 0 < L := (Nat.zero_le z.val).trans_lt z.isLt
  obtain ⟨Z,hZ,⟨E⟩⟩ := hw
  have hb : AtomBank Z.st V ε₀ := by rw [hZ]; exact (physical_bank hγ hu hL m V).1
  obtain ⟨ha,hp⟩ := hb.localize E
  refine ⟨ha,hp,fun n hn => ⟨Z,?_,⟨E⟩⟩⟩
  rw [hZ]
  exact before_inventory hγ hu hL V hn

theorem After.of_witness (hγ : (F₀).InRange γ) (hu : AJGood.UnitBox ω) (m : ℕ) (he : V.Nonempty)
    (hw : ∃ Z : GState L, Z.st = Physical F₀ γ ω m ∧ Nonempty (I1RLDefs.LocIso V Y Z)) :
    After Y V ε₀ := by
  obtain ⟨z,_⟩ := he
  have hL : 0 < L := (Nat.zero_le z.val).trans_lt z.isLt
  obtain ⟨Z,hZ,⟨E⟩⟩ := hw
  have hb : AtomBank Z.st V ε₀ ∧ PendBank Z.st V ε₀ := by rw [hZ]; exact (physical_bank hγ hu hL m V).2
  exact ⟨(hb.1.localize E).1,pending_local hb.2 E⟩

structure Weights (T : QUNv.TwoRun L) (N : ℕ) (B A : ℕ → Finset (Fin L)) (ε : ℝ) : Prop where
  before : ∀ k < N, ∀ U : Finset (Fin L), U.Nonempty → U ⊆ B k → Before (T.rA k).Y U ε k
  after : ∀ k < N, ∀ U : Finset (Fin L), U.Nonempty → U ⊆ A k → After (T.zA k) U ε

end QAGauge.Budget
