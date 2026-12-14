import imbrie.QATestsDiag
import imbrie.QATestsLift
import imbrie.QATestsLiveVisits
import imbrie.QATestsSplitSeed
import imbrie.QATestsWord

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open MBL ImbrieModel PX PX.SB PX.FC
open Birth.Geometry (Ival)

variable {L : ℕ}


/-- At a local pass only the nonzero ordinary entries, positive atoms and
pending entries can occur in nonzero descendants. -/
def LivePieces (b : ℕ) (X Y : State L) (S : Finset (Fin L)) : Prop :=
  ∀ i, (X.ord.entry i).op ≠ 0 → X.part.phys (X.ord.entry i).book ⊆ S →
    Pieces X.part Y b (X.ord.entry i).grade (X.ord.entry i).book

def LiveCopies (X Y : State L) (S : Finset (Fin L)) : Prop :=
  ∀ a, (X.atom a).IsPos → (X.atom a).op ≠ 0 → X.part.phys (X.atom a).book ⊆ S → PosCopy X Y a

def LivePads (X Y : State L) (b : ℕ) (S : Finset (Fin L)) : Prop :=
  ∀ a, (X.atom a).IsPos → (X.atom a).op ≠ 0 → X.part.phys (X.atom a).book ⊆ S →
    Lifted X.part Y b (X.atom a).book

structure LiveFrontier (b : ℕ) (X Y : State L) (S : Finset (Fin L)) : Prop where
  ord : LivePieces b X Y S
  pos : LiveCopies X Y S
  pad : LivePads X Y b S

theorem live_initial (P : PX.Params) (n : Birth.Stage.Numerics) (m : ℤ → Bool)
    (ν : Disorder) (plus : Config L) (Q : PX.Params) (n' : Birth.Stage.Numerics)
    (ω : Disorder) (μ : ℤ → Bool) (plus' : Config L) (h1 : 2 ≤ Q.a 1) (he : P.a = Q.a)
    {S : Finset (Fin L)} (hm : CoupledAgreement ν m μ S) :
    LivePieces (P.a 1) (startStYm P n m ν 0 L plus) (startStYm Q n' μ ω 0 L plus') S := by
  intro i hn hs
  left
  intro d hd
  let V := (I1ZDefs.ordRT (I1YDefs.yOut P m 0 L) i.1).visit
  have hv : ∃ a : Fin L, (a.val : ℤ) = V.lo := i.1.2
  have hvhard : ∀ x : Fin L, V.lo ≤ x.val → (x.val : ℤ) ≤ V.hi → μ x.val = true := by
    intro x h₀ h₁
    have h₂ := h1.trans (he ▸ local_floor_zero P n m ν plus i)
    have hc := clean_ordinary P n m ν L i.1 h₂ hn
    change (Partition.single L).phys (buf V) ⊆ S at hs
    rw [PX.phys_single] at hs
    apply compatible_visit hm hs hc x h₀ h₁
    · have hY := QULa.yRun_hard (mask := m) (o := 0) (L := L) (SB.K P) (SB.K P)
      have h := QULa.ordFamR_hard hY i.1.1 x.val h₀ h₁
      rwa [zero_add] at h
  obtain ⟨U,hu,hul,hub⟩ := trim_visit hv hvhard
  have hV : V.len ≤ ((startStYm P n m ν 0 L plus).ord.entry i).grade := by
    have hmeta := QUSup.ord_metaYm P n m ν 0 L i.1
    refine (congrArg Ival.len hmeta.2).trans_le (LE.le.trans_eq ?_ hmeta.1.symm)
    exact QUSup.ordYm_short P n m ν 0 ((ordIsoYm P n m ν 0 L).e.symm i.1.1)
  have hfloor := (local_floor_zero P n m ν plus i).trans hd
  rw [he] at hfloor
  obtain ⟨k,hg,hb⟩ := record_at_grade Q n' μ ω plus' h1
    (a := U.lo) (T := U.span) hfloor (hul.trans (hV.trans hd)) hu.1 hu.2.1 hu.2.2
  refine ⟨k, hg, ?_⟩
  change (Partition.single L).phys ((startStYm Q n' μ ω 0 L plus').ord.entry k).book = buf U at hb
  have hbook := (PX.phys_single (L := L) _).symm.trans (hb.trans hub)
  change _ = (Partition.single L).rebook (Partition.single L) (buf V)
  rw [Partition.rebook_self]
  exact hbook

theorem live_copies_initial (P : PX.Params) (n : Birth.Stage.Numerics) (m : ℤ → Bool)
    (ν : Disorder) (plus : Config L) (Q : PX.Params) (n' : Birth.Stage.Numerics)
    (ω : Disorder) (μ : ℤ → Bool) (plus' : Config L) (he : P.a = Q.a)
    {S : Finset (Fin L)} (hm : CoupledAgreement ν m μ S) :
    LiveCopies (startStYm P n m ν 0 L plus) (startStYm Q n' μ ω 0 L plus') S := by
  rintro (k | a) ⟨p,x,α,I0,hk⟩ hn hs
  · cases hk
  let z := I1ZDefs.posRT (I1YDefs.yOut P m 0 L) a.1
  have hh : HardOn μ z := by
    intro i hlo hhi
    have hc := clean_positive P n m ν L a.1 hn
    change (Partition.single L).phys (buf z.visit) ⊆ S at hs
    rw [PX.phys_single] at hs
    apply compatible_visit hm hs hc i hlo hhi
    · have hY := QULa.yRun_hard (mask := m) (o := 0) (L := L) (SB.K P) (SB.K P)
      have h := hY.1 _ (List.get_mem _ a.1.1) i.val hlo hhi
      rwa [zero_add] at h
  obtain ⟨b,hb⟩ := diag_match P Q m μ he a hh
  refine Or.inr ⟨Sum.inr b,⟨_,_,_,_,rfl⟩,?_,?_⟩
  · change buf (I1ZDefs.posRT _ b.1).visit = (Partition.single L).rebook (Partition.single L) (buf z.visit)
    rw [Partition.rebook_self, hb]
  · change (I1ZDefs.posRT _ b.1).deg ≤ z.deg
    rw [hb]

theorem live_pads_initial (P : PX.Params) (n : Birth.Stage.Numerics) (m : ℤ → Bool)
    (ν : Disorder) (plus : Config L) (Q : PX.Params) (n' : Birth.Stage.Numerics)
    (ω : Disorder) (μ : ℤ → Bool) (plus' : Config L) (h1 : 2 ≤ Q.a 1) (he : P.a = Q.a)
    {S : Finset (Fin L)} (hm : CoupledAgreement ν m μ S) :
    LivePads (startStYm P n m ν 0 L plus) (startStYm Q n' μ ω 0 L plus') (P.a 1) S := by
  rintro (k | a) ⟨p,x,α,I0,hk⟩ hn hs d hd
  · cases hk
  let z := I1ZDefs.posRT (I1YDefs.yOut P m 0 L) a.1
  have hh : ∀ i : Fin L, z.visit.lo ≤ i.val → (i.val : ℤ) ≤ z.visit.hi → μ i.val = true := by
    intro i hlo hhi
    have hc := clean_positive P n m ν L a.1 hn
    change (Partition.single L).phys (buf z.visit) ⊆ S at hs
    rw [PX.phys_single] at hs
    apply compatible_visit hm hs hc i hlo hhi
    · have hY := QULa.yRun_hard (mask := m) (o := 0) (L := L) (SB.K P) (SB.K P)
      have h := hY.1 _ (List.get_mem _ a.1.1) i.val hlo hhi
      rwa [zero_add] at h
  obtain ⟨U,hu,hul,hub⟩ := trim_visit (V := z.visit) a.1.2 hh
  have hdeg : z.deg < P.a 1 := by
    have h : z.deg ≤ P.a 1 - 1 := by
      rw [show z.deg = (posTermYm P n m ν 0 L a.1).degree from
        (QUSup.pos_metaYm P n m ν 0 L a.1).1]
      exact (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _
        (Fin.cast (outRelYm P n m ν 0 L).diag.length.symm a.1.1))).2
    rw [← he] at h1
    omega
  have hlen : z.visit.len ≤ z.deg :=
    (QULn.yRun_span (L := L) (SB.K P) m 0 (SB.K P)).1 _ (List.get_mem _ a.1.1)
  have hfloor : Q.a 1 ≤ d := by rw [← he]; exact hd
  obtain ⟨i,hg,hb⟩ := record_at_grade Q n' μ ω plus' h1 (a := U.lo) (T := U.span)
    hfloor (hul.trans (hlen.trans (hdeg.le.trans hd))) hu.1 hu.2.1 hu.2.2
  refine ⟨i,hg,?_⟩
  change (Partition.single L).phys ((startStYm Q n' μ ω 0 L plus').ord.entry i).book = buf U at hb
  change _ = (Partition.single L).rebook (Partition.single L) (buf z.visit)
  rw [Partition.rebook_self]
  exact (PX.phys_single (L := L) _).symm.trans (hb.trans hub)

end QATests
