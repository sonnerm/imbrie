import imbrie.QATailBracket
import imbrie.QATailFork

/-! # A surviving shell either inherits a crossing or produces one on a connector -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX

namespace QATail
variable {L : ℕ} {σ : QPBXT.SInfo L} {R : Finset ℕ} {a b : ℕ} {Y : State L} {A : Op L}

structure Pass (Y : State L) (a b : ℕ) (R : Finset ℕ) (A : Op L) : Prop where
  before : b ∉ R → QFClsPin.BlkD (strip Y a b) A
  after : a ∈ R → b ∈ R → QFClsPin.dph (strip Y a b) A = 0

theorem Pass.signal (h : Pass Y a b R A) (hi : QUPortLen.IvN R)
    (hs : MFI.SupportedOn (QRM7.QCurrentTail.cellSites Y R) A) :
    Signal Y a b R A := ⟨hi,hs,h.before,h.after⟩

theorem Signal.pass (h : Signal Y a b R A) : Pass Y a b R A := ⟨h.before,h.after⟩

theorem Pass.scale (c : ℂ) (h : Pass Y a b R A) : Pass Y a b R (c • A) := by
  constructor
  · intro hb
    rw [QFClsPin.blkD_iff_dph,QFClsPin.dph_smul,(QFClsPin.blkD_iff_dph _ _).mp (h.before hb)]
  · intro ha hb
    rw [QFClsPin.dph_smul,h.after ha hb,smul_zero]

theorem Pass.unary {k : QPBXT.UKind L} {T : Finset (Fin L)} {z w : Config L} {N : QPBXTC.CLEx L}
    (h : Pass Y a b R (QPBXTC.CLEx.lEvalC N)) (hk : QFClsTrS.UkOK (strip Y a b) k) :
    Pass Y a b R (QPBXTC.CLEx.lEvalC (.un k T z w N)) :=
  ⟨fun hb => QFClsTrP.bd_plug (f := .un k T z w) hk (h.before hb),
    fun ha hb => QFClsTrP.kill_plug (f := .un k T z w) hk (h.after ha hb)⟩

section Shell
variable {n : ℕ} {T : Finset (Fin L)} {z w : Config L}
    {U : Fin n → Finset (Fin L)} {u v : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L}
    {s : QPBXTC.CLEx L} {c : ℝ} {κ : Config L → Config L → ℝ} {nums : Fin n → QPBXTC.NumD L}
    {D : Fin n → Finset ℕ}

def Change (Y : State L) (T : Finset (Fin L)) (z w : Config L) (x : ℕ) : Prop :=
  ∃ y ∈ T, QUY1Tree.rootCell Y y.val = x ∧ z y ≠ w y

local notation "N₀" => QPBXTC.CLEx.shell σ c κ T z w s n nums U u v as

theorem conn_nz (hz : QPBXTC.CLEx.lEvalC N₀ ≠ 0) (k : Fin n) (K : Finset (Fin L)) :
    QFClsPin.dph K (QPBXTC.CLEx.lEvalC (as k)) ≠ 0 := by
  intro hd
  apply hz
  have h0 : QPBXTC.numF (nums k) (QPBXW.cmp (U k) (u k) (v k) (QPBXTC.CLEx.lEvalC (as k))) = 0 := by
    have hx : QFClsPin.dph K (QPBXW.cmp (U k) (u k) (v k) (QPBXTC.CLEx.lEvalC (as k))) = 0 :=
      QFClsTrP.dph_cmp_zero_of hd
    have hdiag : ∀ x : Config L, QPBXW.cmp (U k) (u k) (v k) (QPBXTC.CLEx.lEvalC (as k)) x x = 0 := by
      intro x
      have h := congrFun (congrFun hx x) x
      rw [QFClsPin.dph_apply] at h
      simpa using h
    funext x y
    simp [QPBXTC.numF,QPBXTC.numV,hdiag]
  have hk : (∏ j, QPBXTC.numF (nums j) (QPBXW.cmp (U j) (u j) (v j) (QPBXTC.CLEx.lEvalC (as j)))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) h0
  rw [QPBXTC.CLEx.lEvalC,hk,mul_zero,QFClsTrP.shellHom_zero_ker]

theorem shell_cross (hz : QPBXTC.CLEx.lEvalC N₀ ≠ 0) (hr : QUPortLen.IvN R) (hd : ∀ k, QUPortLen.IvN (D k))
    (ports : ∀ k, ∃ x ∈ R, x ∈ D k ∧ Change Y T z w x)
    (hp : a ∈ R → b ∈ R → QFClsPin.dph (strip Y a b) (QPBXTC.CLEx.lEvalC s) = 0)
    (hc : ∀ k, a ∈ D k → b ∈ D k → QFClsPin.dph (strip Y a b) (QPBXTC.CLEx.lEvalC (as k)) = 0)
    (ha : a ∈ R ∪ Finset.univ.biUnion D) (hb : b ∈ R ∪ Finset.univ.biUnion D) :
    QFClsPin.dph (strip Y a b) (QPBXTC.CLEx.lEvalC N₀) = 0 := by
  have no : ∀ k, a ∈ D k → b ∉ D k := fun k h1 h2 => conn_nz hz k _ (hc _ h1 h2)
  rcases fork hr hd ports ha hb no with ⟨h1,h2⟩|⟨x,hx,y,hy,he,hn⟩
  · exact QFClsTrP.dph_shellHom_zero _ _ (QFClsTrP.dph_cmp_zero_of (hp h1 h2))
  · refine QFClsTrP.shellKill L _ σ c κ T z w s n nums U u v as y ?_ hy hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,he.symm ▸ hx⟩

end Shell

end QATail
