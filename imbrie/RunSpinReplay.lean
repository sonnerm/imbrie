import imbrie.RunSpinArithmetic

/-! Correspondence of the rational one-spin arithmetic with the lists of the physical run.
Erasing the tail is used only to read finitely many low grades and creation tests. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun.Spin
open Prefix
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)
variable {N : ℕ}

structure PView where
  born : ℕ
  raw : Regular 1
  listed : List (Regular 1)

def view (p : Packet 1 N) : PView := ⟨p.born,p.raw,p.listed⟩

structure OriginQ where
  born : ℕ
  raw : Atom
  listed : List Atom

def viewQ (p : OriginQ) : PView := ⟨p.born,encode false p.raw,p.listed.map (encode false)⟩

def wordsQ (N : ℕ) (w : ℕ → List Atom) := (List.range N).flatMap w

theorem words_map (w : ℕ → List Atom) (N : ℕ) :
    finiteWords N (fun k => (w k).map (encode false)) = (wordsQ N w).map (encode false) := by
  simp [finiteWords,wordsQ,List.map_flatMap]

def shiftQ (N : ℕ) (G : List Atom) (p : OriginQ) : OriginQ :=
  {p with listed := wordsQ N (expQ false G p.listed)}
def createQ (N j : ℕ) (G : List Atom) (raw : Atom) : OriginQ :=
  ⟨j,raw,wordsQ N (expQ true G [raw])⟩

theorem old_views (G : List Atom) (qs : List OriginQ) (ps : List (Packet 1 N))
    (h : ps.map view = qs.map viewQ) :
    (ps.map (oldPacket (G.map (encode true)))).map view = (qs.map (shiftQ N G)).map viewQ := by
  let f (p : PView) : PView := {p with listed := finiteWords N (expansion false (G.map (encode true)) p.listed)}
  change ((ps.map _).map view) = _
  calc _ = (ps.map view).map f := by simp [List.map_map,f,view,oldPacket]
       _ = _ := by
        rw [h]
        simp only [List.map_map,Function.comp_def]
        apply List.map_congr_left
        intro p _
        simp only [f,viewQ,shiftQ,funext (encode_exp false G p.listed),words_map]

theorem new_views (j : ℕ) (G X : List Atom) (r : Regular 1 → Regular 1) (q : Atom → Atom)
    (h : ∀ x ∈ X, r (encode false x) = encode false (q x)) :
    ((X.map (encode false)).map (newPacket N j (G.map (encode true)) r)).map view =
      (X.map (fun x => createQ N j G (q x))).map viewQ := by
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro x hx
  simp only [newPacket,view,createQ,viewQ,h x hx]
  have eq (p : ℕ) : expansion true (G.map (encode true)) [encode false (q x)] p =
      (expQ true G [q x] p).map (encode false) := encode_exp true G [q x] p
  rw [funext eq,words_map]

structure Snap where
  D : List Atom
  V : List Atom
  P : List OriginQ

def Snap.matches (q : Snap) (s : State 1 N) (ps : List (Packet 1 N)) : Prop :=
  s.diagonal = q.D.map (encode false) ∧ s.regular = q.V.map (encode false) ∧ ps.map view = q.P.map viewQ

def tick (N j : ℕ) (win : ℕ → Bool) (gen raw : Atom → Atom) (prefixMode : Bool) (s : Snap) : Snap :=
  let C := s.V.filter fun x => win x.degree
  let carry := s.V.filter fun x => !win x.degree
  let d := C.map diagQ
  let D := s.D ++ d
  let P := C.map offQ
  let G := P.map gen
  ⟨D,carry ++ wordsQ N (corrQ G P ((if prefixMode then D else d)++carry)),
    s.P.map (shiftQ N G) ++ P.map (fun x => createQ N j G (raw x))⟩

theorem step_matches (q : Snap) (s : State 1 N) (ps : List (Packet 1 N)) (m : q.matches s ps)
    (j : ℕ) (win : ℕ → Bool) (gen : Regular 1 → Generator 1) (raw : Regular 1 → Regular 1)
    (g r : Atom → Atom) (pre : Bool)
    (ig : ∀ x ∈ (q.V.filter fun z => win z.degree).map offQ, gen (encode false x) = encode true (g x))
    (ir : ∀ x ∈ (q.V.filter fun z => win z.degree).map offQ, raw (encode false x) = encode false (r x)) :
    let C := s.regular.filter fun x => win x.degree
    let carry := s.regular.filter fun x => !win x.degree
    let D := s.diagonal ++ C.map diagonalPart
    let P := C.map Prefix.offPart
    let G := P.map gen
    let t := tick N j win g r pre q
    D = t.D.map (encode false) ∧
      carry ++ finiteWords N (correction G P ((if pre then D else C.map diagonalPart)++carry)) =
        t.V.map (encode false) ∧
      ((ps.map (oldPacket G) ++ P.map (newPacket N j G raw)).map view) = t.P.map viewQ := by
  intro C carry D P G t
  let cq := q.V.filter fun x => win x.degree
  let kq := q.V.filter fun x => !win x.degree
  let pq := cq.map offQ
  have hc : C = cq.map (encode false) := by simp [C,cq,m.2.1,List.filter_map,encode,Function.comp_def]
  have hk : carry = kq.map (encode false) := by simp [carry,kq,m.2.1,List.filter_map,encode,Function.comp_def]
  have hd : C.map diagonalPart = (cq.map diagQ).map (encode false) := by simp [hc,List.map_map,Function.comp_def,(encode_parts _).1]
  have hp : P = pq.map (encode false) := by simp [P,pq,hc,List.map_map,Function.comp_def,(encode_parts _).2]
  have hg : G = (pq.map g).map (encode true) := by
    simp only [G,hp,List.map_map,Function.comp_def]
    exact List.map_congr_left ig
  have dr : D = (q.D++cq.map diagQ).map (encode false) := by simp [D,hd,m.1]
  have seed : (if pre then D else C.map diagonalPart)++carry =
      ((if pre then q.D++cq.map diagQ else cq.map diagQ)++kq).map (encode false) := by
    cases pre <;> simp [dr,hd,hk]
  refine ⟨dr,?_,?_⟩
  · rw [seed,hg,hp,hk]
    rw [funext (encode_corr (pq.map g) pq ((if pre then q.D++cq.map diagQ else cq.map diagQ)++kq)),words_map]
    exact (List.map_append ..).symm
  · rw [List.map_append,hg,old_views _ _ _ m.2.2,hp,new_views _ _ _ _ _ ir]
    simp [t,tick,pq,cq]

theorem prefix_inverse_model (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (h c : ℚ)
    (bare : bareEnergy ω o (L := 1) = energies h)
    (f : χ.fδ (cutoff n ω o (Ival.point 0)) (2*h) = c) (x : Atom) :
    invert χ n ω o (encode false x) = encode true (genQ x.degree c x) := by
  rw [← encode_inverse χ _ h c x.degree f]
  apply sameTermAux
  where sameTermAux : invert χ n ω o (encode false x) =
          fullInverse χ (cutoff n ω o (Ival.point 0)) (energies h) x.degree (encode false x) := by
          have eq : max 1 x.degree = x.degree := max_eq_right x.positive
          simp [invert,fullInverse,encode,gap,bare,eq]

theorem prefix_raw_model (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (h c : ℚ)
    (bare : bareEnergy ω o (L := 1) = energies h)
    (f : χ.fδ (cutoff n ω o (Ival.point 0)) (2*h) = c) (x : Atom) :
    residual χ n ω o (encode false x) = encode false (rawQ h c x) := by
  rw [← encode_raw χ _ h c f]
  simp [Prefix.residual,rawRegular,invert,fullInverse,encode,gap,bare]

end ImbrieModel.RegularRun.Spin
