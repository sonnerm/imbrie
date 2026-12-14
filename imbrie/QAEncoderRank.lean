import imbrie.QAEncoderIntervals
import imbrie.QAEncoderInitial

/-! # Packing repeated connector charges by intervening events

At a point common to two nested charges, it suffices that an event
occurred in between whose interval contains the point. Events may
overlap, and a different witness may be used at each point. Sorting
the charges by the number of earlier events at that point leaves an
antichain at each rank.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX

namespace QAEncoder.Launch
variable {L : ℕ} {ι : Type}

structure Events (ι : Type) where
  source : Finset ι
  region : ι → Finset ℤ
  before : Path → ι → Prop

namespace Events
variable (e : Events ι)

def price : ℕ := ∑ i ∈ e.source, (e.region i).card

def near (z : ℤ) := e.source.filter (fun i => z ∈ e.region i)

def rank (p : Path) (z : ℤ) : ℕ := ((e.near z).filter (e.before p)).card

theorem rank_le (p : Path) (z : ℤ) : e.rank p z ≤ (e.near z).card := card_filter_le _ _

def Between (p q : Path) (z : ℤ) : Prop :=
  (∀ i ∈ e.source, e.before p i → e.before q i) ∧
  ∃ i ∈ e.source, z ∈ e.region i ∧ e.before q i ∧ ¬e.before p i

theorem rank_lt {p q : Path} {z : ℤ} (h : e.Between p q z) : e.rank p z < e.rank q z := by
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,h.1 i (mem_filter.mp hi).1 hh⟩
  · intro hs
    obtain ⟨i,hi,hz,hq,hp⟩ := h.2
    exact hp (mem_filter.mp (hs (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hz⟩,hq⟩))).2

theorem total (W : Finset ℤ) : ∑ z ∈ W, (e.near z).card ≤ e.price := by
  calc
    _ = ∑ z ∈ W, ∑ i ∈ e.source, if z ∈ e.region i then 1 else 0 := by
      simp only [sum_boole,Nat.cast_id,near]
    _ ≤ e.price := by
      rw [sum_comm]
      simp only [sum_boole,Nat.cast_id]
      refine sum_le_sum fun i _ => card_le_card ?_
      exact fun _ hz => (mem_filter.mp hz).2

private theorem width (B : Finset Path) (z : ℤ) (A : Finset Path)
    (hn : Forks.Narrow A) (hw : ∀ p ∈ B, ∃ q ∈ A, p <+: q)
    (h : ∀ p ∈ B, ∀ q ∈ B, p <+: q → p ≠ q → e.Between p q z) :
    B.card ≤ 2 * ((e.near z).card + 1) := by
  let I := range ((e.near z).card + 1)
  let layer := fun k => B.filter (fun p => e.rank p z = k)
  have hsub : B ⊆ I.biUnion layer := fun p hp => mem_biUnion.mpr
    ⟨e.rank p z,mem_range.mpr (Nat.lt_succ_of_le (e.rank_le p z)),mem_filter.mpr ⟨hp,rfl⟩⟩
  refine le_trans ((card_le_card hsub).trans card_biUnion_le) ?_
  have hc (k : ℕ) : (layer k).card ≤ 2 := by
    refine shrink hn ?_ (fun p hp => hw p (mem_filter.mp hp).1)
    intro p hp q hq he
    obtain ⟨hp,hpk⟩ := mem_filter.mp hp
    obtain ⟨hq,hqk⟩ := mem_filter.mp hq
    by_contra hne
    exact (hpk.trans hqk.symm).not_lt (e.rank_lt (h p hp q hq he hne))
  simpa only [sum_const,smul_eq_mul,mul_comm,I,card_range] using
    (sum_le_sum (s := I) fun k _ => hc k)

theorem aggregate (B : Finset Path) (D : Path → Finset ℤ) (W : Finset ℤ)
    (hs : ∀ p ∈ B, D p ⊆ W)
    (hn : ∀ z, ∃ A, Forks.Narrow A ∧ ∀ p ∈ B, z ∈ D p → ∃ q ∈ A, p <+: q)
    (h : ∀ p ∈ B, ∀ q ∈ B, p <+: q → p ≠ q → ∀ z ∈ D p, z ∈ D q → e.Between p q z) :
    ∑ p ∈ B, (D p).card ≤ 2 * (e.price + W.card) := by
  calc
    _ = ∑ p ∈ B, ∑ z ∈ W, if z ∈ D p then 1 else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [sum_boole]
      exact congrArg card (show D p = W.filter (· ∈ D p) by
        ext z
        exact ⟨fun hz => mem_filter.mpr ⟨hs p hp hz,hz⟩,fun hz => (mem_filter.mp hz).2⟩)
    _ ≤ ∑ z ∈ W, 2 * ((e.near z).card + 1) := by
      rw [sum_comm]
      simp only [sum_boole,Nat.cast_id]
      refine sum_le_sum fun z _ => ?_
      obtain ⟨A,hA,hz⟩ := hn z
      refine e.width _ z A hA ?_ ?_
      · intro p hp
        exact hz p (mem_filter.mp hp).1 (mem_filter.mp hp).2
      · intro p hp q hq le ne
        obtain ⟨hp,h₁⟩ := mem_filter.mp hp
        obtain ⟨hq,h₂⟩ := mem_filter.mp hq
        exact h p hp q hq le ne z h₁ h₂
    _ ≤ 2 * (e.price + W.card) := by
      rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (e.total W) le_rfl)

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

theorem packed (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t))
    (B : Finset Path) (D : Path → Finset ℤ) (hd : ∀ p ∈ B, Inside τ.toL p (D p))
    (h : ∀ p ∈ B, ∀ q ∈ B, p <+: q → p ≠ q → ∀ z ∈ D p, z ∈ D q → e.Between p q z) :
    ∑ p ∈ B, (D p).card ≤ 2 * e.price + 1098 * QPT2Cover.grade F γ ω L j i := by
  let W := QPLiveM.rootS (QPBXTC.texShellAtC F γ ω L j i t)
  have hu : QPBXEncF.usubF τ.toL = QPBXT.img W :=
    QPCodex.tracked_eq_rootWindow (QXFinal.legal_X P.densityBound hγ) hf.1 j i t _ hτ
  have hw : (QPBXT.ivOf W).len ≤ 549 * QPT2Cover.grade F γ ω L j i := by
    exact_mod_cast QPLiveM.rootWinR_F3_549g hγ L ω j i t hf
  have hh := (Trace.hull_bound hu.subset).trans hw
  refine (e.aggregate B D (QREBGuide.hullI (QPBXEncF.usubF τ.toL)) (fun p hp => (hd p hp).sub) ?_ h).trans ?_
  · intro z
    exact ⟨_,Forks.narrow hγ hf hτ (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j) z.toNat),fun p hp hz =>
      (hd p hp).sees _ hz⟩
  · rw [← QREBGuide.hullLen_eq_card]
    omega

end Events
end QAEncoder.Launch
