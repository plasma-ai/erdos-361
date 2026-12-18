module

public import Erdos361.Certificates.Row23Windows.Sound
import Erdos361.Certificates.Row23Windows.Claim5Batch00
import Erdos361.Certificates.Row23Windows.Claim5Batch01
import Erdos361.Certificates.Row23Windows.Claim5Batch02
import Erdos361.Certificates.Row23Windows.Claim5Batch03
import Erdos361.Certificates.Row23Windows.Claim5Batch04
import Erdos361.Certificates.Row23Windows.Claim5Batch05
import Erdos361.Certificates.Row23Windows.Claim5Batch06
import Erdos361.Certificates.Row23Windows.Claim5Batch07
import Erdos361.Certificates.Row23Windows.Claim5Batch08
import Erdos361.Certificates.Row23Windows.Claim5Batch09
import Erdos361.Certificates.Row23Windows.Claim5Batch10
import Erdos361.Certificates.Row23Windows.Claim5Batch11
import Erdos361.Certificates.Row23Windows.Claim5Batch12
import Erdos361.Certificates.Row23Windows.Claim5Batch13
import Erdos361.Certificates.Row23Windows.Claim5Batch14
import Erdos361.Certificates.Row23Windows.Claim5Batch15
import Erdos361.Certificates.Row23Windows.Claim5Batch16
import Erdos361.Certificates.Row23Windows.Claim5Batch17
import Erdos361.Certificates.Row23Windows.Claim5Batch18
import Erdos361.Certificates.Row23Windows.Claim5Batch19
import Erdos361.Certificates.Row23Windows.Claim5Batch20
import Erdos361.Certificates.Row23Windows.Claim5Batch21
import Erdos361.Certificates.Row23Windows.Claim5Batch22
import Erdos361.Certificates.Row23Windows.Claim5Batch23
import Erdos361.Certificates.Row23Windows.Claim5Batch24
import Erdos361.Certificates.Row23Windows.Claim5Batch25
import Erdos361.Certificates.Row23Windows.Claim5Batch26
import Erdos361.Certificates.Row23Windows.Claim5Batch27
import Erdos361.Certificates.Row23Windows.Claim5Batch28
import Erdos361.Certificates.Row23Windows.Claim5Batch29
import Erdos361.Certificates.Row23Windows.Claim5Batch30
import Erdos361.Certificates.Row23Windows.Claim5Batch31
import Erdos361.Certificates.Row23Windows.Claim5Batch32
import Erdos361.Certificates.Row23Windows.Claim5Batch33
import Erdos361.Certificates.Row23Windows.Claim5Batch34
import Erdos361.Certificates.Row23Windows.Claim5Batch35
import Erdos361.Certificates.Row23Windows.Claim5Batch36
import Erdos361.Certificates.Row23Windows.Claim5Batch37
import Erdos361.Certificates.Row23Windows.Claim5Batch38
import Erdos361.Certificates.Row23Windows.Claim5Batch39
import Erdos361.Certificates.Row23Windows.Claim5Batch40
import Erdos361.Certificates.Row23Windows.Claim5Batch41
import Erdos361.Certificates.Row23Windows.Claim5Batch42
import Erdos361.Certificates.Row23Windows.Claim5Batch43
import Erdos361.Certificates.Row23Windows.Claim5Batch44
import Erdos361.Certificates.Row23Windows.Claim5Batch45
import Erdos361.Certificates.Row23Windows.Claim5Batch46
import Erdos361.Certificates.Row23Windows.Claim5Batch47
import Erdos361.Certificates.Row23Windows.Claim5Batch48
import Erdos361.Certificates.Row23Windows.Claim5Batch49
import Erdos361.Certificates.Row23Windows.Claim5Batch50
import Erdos361.Certificates.Row23Windows.Claim5Batch51
import Erdos361.Certificates.Row23Windows.Claim5Batch52
import Erdos361.Certificates.Row23Windows.Claim5Batch53
import Erdos361.Certificates.Row23Windows.Claim5Batch54
import Erdos361.Certificates.Row23Windows.Claim5Batch55
import Erdos361.Certificates.Row23Windows.Claim5Batch56
import Erdos361.Certificates.Row23Windows.Claim5Batch57
import Erdos361.Certificates.Row23Windows.Claim5Batch58
import Erdos361.Certificates.Row23Windows.Claim5Batch59
import Erdos361.Certificates.Row23Windows.Claim5Batch60
import Erdos361.Certificates.Row23Windows.Claim5Batch61
import Erdos361.Certificates.Row23Windows.Claim5Batch62
import Erdos361.Certificates.Row23Windows.Claim5Batch63
import Erdos361.Certificates.Row23Windows.Claim5Batch64
import Erdos361.Certificates.Row23Windows.Claim5Batch65
import Erdos361.Certificates.Row23Windows.Claim5Batch66
import Erdos361.Certificates.Row23Windows.Claim5Batch67
import Erdos361.Certificates.Row23Windows.Claim5Batch68
import Erdos361.Certificates.Row23Windows.Claim5Batch69
import Erdos361.Certificates.Row23Windows.Claim5Batch70
import Erdos361.Certificates.Row23Windows.Claim7Batch00
import Erdos361.Certificates.Row23Windows.Claim7Batch01
import Erdos361.Certificates.Row23Windows.Claim7Batch02
import Erdos361.Certificates.Row23Windows.Claim7Batch03
import Erdos361.Certificates.Row23Windows.Claim7Batch04
import Erdos361.Certificates.Row23Windows.Claim7Batch05

/-! # The two closed Row 23 window covers -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

theorem claim5Cover : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 399⟩, ⟨427, 49999⟩⟩ .five :=
  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 399⟩, ⟨427, 49999⟩⟩) (m := ⟨11, 1999⟩)
    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 399⟩, ⟨11, 1999⟩⟩) (m := ⟨1, 249⟩)
      (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 399⟩, ⟨1, 249⟩⟩) (m := ⟨13, 3999⟩)
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 399⟩, ⟨13, 3999⟩⟩) (m := ⟨57, 19999⟩)
          claim5Chunk000
          claim5Chunk001)
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 3999⟩, ⟨1, 249⟩⟩) (m := ⟨9, 2499⟩)
          claim5Chunk002
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨9, 2499⟩, ⟨1, 249⟩⟩) (m := ⟨19, 4999⟩)
            claim5Chunk003
            claim5Chunk004)))
      (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 249⟩, ⟨11, 1999⟩⟩) (m := ⟨19, 3999⟩)
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 249⟩, ⟨19, 3999⟩⟩) (m := ⟨87, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 249⟩, ⟨87, 19999⟩⟩) (m := ⟨83, 19999⟩)
            claim5Chunk005
            claim5Chunk006)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨87, 19999⟩, ⟨19, 3999⟩⟩) (m := ⟨91, 19999⟩)
            claim5Chunk007
            claim5Chunk008))
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 3999⟩, ⟨11, 1999⟩⟩) (m := ⟨51, 9999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 3999⟩, ⟨51, 9999⟩⟩) (m := ⟨49, 9999⟩)
            claim5Chunk009
            claim5Chunk010)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨51, 9999⟩, ⟨11, 1999⟩⟩) (m := ⟨53, 9999⟩)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨51, 9999⟩, ⟨53, 9999⟩⟩) (m := ⟨13, 2499⟩)
              claim5Chunk011
              claim5Chunk012)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨53, 9999⟩, ⟨11, 1999⟩⟩) (m := ⟨27, 4999⟩)
              claim5Chunk013
              claim5Chunk014)))))
    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨11, 1999⟩, ⟨427, 49999⟩⟩) (m := ⟨7, 999⟩)
      (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨11, 1999⟩, ⟨7, 999⟩⟩) (m := ⟨1, 159⟩)
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨11, 1999⟩, ⟨1, 159⟩⟩) (m := ⟨117, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨11, 1999⟩, ⟨117, 19999⟩⟩) (m := ⟨113, 19999⟩)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨11, 1999⟩, ⟨113, 19999⟩⟩) (m := ⟨111, 19999⟩)
              claim5Chunk015
              claim5Chunk016)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨113, 19999⟩, ⟨117, 19999⟩⟩) (m := ⟨23, 3999⟩)
              claim5Chunk017
              claim5Chunk018))
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨117, 19999⟩, ⟨1, 159⟩⟩) (m := ⟨121, 19999⟩)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨117, 19999⟩, ⟨121, 19999⟩⟩) (m := ⟨119, 19999⟩)
              claim5Chunk019
              claim5Chunk020)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨121, 19999⟩, ⟨1, 159⟩⟩) (m := ⟨123, 19999⟩)
              claim5Chunk021
              claim5Chunk022)))
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 159⟩, ⟨7, 999⟩⟩) (m := ⟨33, 4999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 159⟩, ⟨33, 4999⟩⟩) (m := ⟨4, 624⟩)
            claim5Chunk023
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨4, 624⟩, ⟨33, 4999⟩⟩) (m := ⟨13, 1999⟩)
              claim5Chunk024
              claim5Chunk025))
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨33, 4999⟩, ⟨7, 999⟩⟩) (m := ⟨17, 2499⟩)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨33, 4999⟩, ⟨17, 2499⟩⟩) (m := ⟨67, 9999⟩)
              claim5Chunk026
              claim5Chunk027)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 2499⟩, ⟨7, 999⟩⟩) (m := ⟨69, 9999⟩)
              claim5Chunk028
              claim5Chunk029))))
      (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨7, 999⟩, ⟨427, 49999⟩⟩) (m := ⟨31, 3999⟩)
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨7, 999⟩, ⟨31, 3999⟩⟩) (m := ⟨147, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨7, 999⟩, ⟨147, 19999⟩⟩) (m := ⟨143, 19999⟩)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨7, 999⟩, ⟨143, 19999⟩⟩) (m := ⟨141, 19999⟩)
              claim5Chunk030
              claim5Chunk031)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨143, 19999⟩, ⟨147, 19999⟩⟩) (m := ⟨29, 3999⟩)
              claim5Chunk032
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨29, 3999⟩, ⟨147, 19999⟩⟩) (m := ⟨73, 9999⟩)
                claim5Chunk033
                claim5Chunk034)))
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨147, 19999⟩, ⟨31, 3999⟩⟩) (m := ⟨151, 19999⟩)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨147, 19999⟩, ⟨151, 19999⟩⟩) (m := ⟨149, 19999⟩)
              claim5Chunk035
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨149, 19999⟩, ⟨151, 19999⟩⟩) (m := ⟨3, 399⟩)
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨149, 19999⟩, ⟨3, 399⟩⟩) (m := ⟨299, 39999⟩)
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨149, 19999⟩, ⟨299, 39999⟩⟩) (m := ⟨597, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨149, 19999⟩, ⟨597, 79999⟩⟩) (m := ⟨1193, 159999⟩)
                      claim5Chunk036
                      claim5Chunk037)
                    claim5Chunk038)
                  claim5Chunk039)
                claim5Chunk040))
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨151, 19999⟩, ⟨31, 3999⟩⟩) (m := ⟨153, 19999⟩)
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨151, 19999⟩, ⟨153, 19999⟩⟩) (m := ⟨19, 2499⟩)
                claim5Chunk041
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 2499⟩, ⟨153, 19999⟩⟩) (m := ⟨61, 7999⟩)
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 2499⟩, ⟨61, 7999⟩⟩) (m := ⟨609, 79999⟩)
                    claim5Chunk042
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨609, 79999⟩, ⟨61, 7999⟩⟩) (m := ⟨1219, 159999⟩)
                      claim5Chunk043
                      claim5Chunk044))
                  claim5Chunk045))
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨153, 19999⟩, ⟨31, 3999⟩⟩) (m := ⟨77, 9999⟩)
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨153, 19999⟩, ⟨77, 9999⟩⟩) (m := ⟨307, 39999⟩)
                  claim5Chunk046
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨307, 39999⟩, ⟨77, 9999⟩⟩) (m := ⟨123, 15999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨307, 39999⟩, ⟨123, 15999⟩⟩) (m := ⟨1229, 159999⟩)
                      claim5Chunk047
                      claim5Chunk048)
                    claim5Chunk049))
                claim5Chunk050))))
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨31, 3999⟩, ⟨427, 49999⟩⟩) (m := ⟨163, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨31, 3999⟩, ⟨163, 19999⟩⟩) (m := ⟨159, 19999⟩)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨31, 3999⟩, ⟨159, 19999⟩⟩) (m := ⟨157, 19999⟩)
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨31, 3999⟩, ⟨157, 19999⟩⟩) (m := ⟨39, 4999⟩)
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨31, 3999⟩, ⟨39, 4999⟩⟩) (m := ⟨311, 39999⟩)
                  claim5Chunk051
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨311, 39999⟩, ⟨39, 4999⟩⟩) (m := ⟨623, 79999⟩)
                    claim5Chunk052
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨623, 79999⟩, ⟨39, 4999⟩⟩) (m := ⟨1247, 159999⟩)
                      claim5Chunk053
                      claim5Chunk054)))
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨39, 4999⟩, ⟨157, 19999⟩⟩) (m := ⟨313, 39999⟩)
                  claim5Chunk055
                  claim5Chunk056))
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨157, 19999⟩, ⟨159, 19999⟩⟩) (m := ⟨79, 9999⟩)
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨157, 19999⟩, ⟨79, 9999⟩⟩) (m := ⟨63, 7999⟩)
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨157, 19999⟩, ⟨63, 7999⟩⟩) (m := ⟨629, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨157, 19999⟩, ⟨629, 79999⟩⟩) (m := ⟨1257, 159999⟩)
                      claim5Chunk057
                      claim5Chunk058)
                    claim5Chunk059)
                  claim5Chunk060)
                claim5Chunk061))
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨159, 19999⟩, ⟨163, 19999⟩⟩) (m := ⟨161, 19999⟩)
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨159, 19999⟩, ⟨161, 19999⟩⟩) (m := ⟨1, 124⟩)
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨159, 19999⟩, ⟨1, 124⟩⟩) (m := ⟨319, 39999⟩)
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨159, 19999⟩, ⟨319, 39999⟩⟩) (m := ⟨637, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨159, 19999⟩, ⟨637, 79999⟩⟩) (m := ⟨1273, 159999⟩)
                      claim5Chunk062
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1273, 159999⟩, ⟨637, 79999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1273, 159999⟩, ⟨637, 79999⟩⟩) (m := ⟨2547, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1273, 159999⟩, ⟨2547, 319999⟩⟩) (m := ⟨5093, 639999⟩)
                            claim5Chunk063
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5093, 639999⟩, ⟨2547, 319999⟩⟩) (m := ⟨10187, 1279999⟩)
                              claim5Chunk064
                              claim5Chunk065))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2547, 319999⟩, ⟨637, 79999⟩⟩) (m := ⟨1019, 127999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2547, 319999⟩, ⟨1019, 127999⟩⟩) (m := ⟨10189, 1279999⟩)
                              claim5Chunk066
                              claim5Chunk067)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1019, 127999⟩, ⟨637, 79999⟩⟩) (m := ⟨10191, 1279999⟩)
                              claim5Chunk068
                              claim5Chunk069)))
                        claim5Chunk070))
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨637, 79999⟩, ⟨319, 39999⟩⟩) (m := ⟨51, 6399⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨637, 79999⟩, ⟨51, 6399⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨637, 79999⟩, ⟨51, 6399⟩⟩) (m := ⟨2549, 319999⟩)
                          claim5Chunk071
                          claim5Chunk072)
                        claim5Chunk073)
                      claim5Chunk074))
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨319, 39999⟩, ⟨1, 124⟩⟩) (m := ⟨639, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨319, 39999⟩, ⟨639, 79999⟩⟩) (m := ⟨1277, 159999⟩)
                      claim5Chunk075
                      claim5Chunk076)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨639, 79999⟩, ⟨1, 124⟩⟩) (m := ⟨1279, 159999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨639, 79999⟩, ⟨1279, 159999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨639, 79999⟩, ⟨1279, 159999⟩⟩) (m := ⟨2557, 319999⟩)
                          claim5Chunk077
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2557, 319999⟩, ⟨1279, 159999⟩⟩) (m := ⟨1023, 127999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2557, 319999⟩, ⟨1023, 127999⟩⟩) (m := ⟨10229, 1279999⟩)
                              claim5Chunk078
                              claim5Chunk079)
                            claim5Chunk080))
                        claim5Chunk081)
                      claim5Chunk082)))
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 124⟩, ⟨161, 19999⟩⟩) (m := ⟨321, 39999⟩)
                  claim5Chunk083
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨321, 39999⟩, ⟨161, 19999⟩⟩) (m := ⟨643, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨321, 39999⟩, ⟨643, 79999⟩⟩) (m := ⟨257, 31999⟩)
                      claim5Chunk084
                      claim5Chunk085)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨643, 79999⟩, ⟨161, 19999⟩⟩) (m := ⟨1287, 159999⟩)
                      claim5Chunk086
                      claim5Chunk087))))
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨161, 19999⟩, ⟨163, 19999⟩⟩) (m := ⟨81, 9999⟩)
                claim5Chunk088
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨81, 9999⟩, ⟨163, 19999⟩⟩) (m := ⟨13, 1599⟩)
                  claim5Chunk089
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 1599⟩, ⟨163, 19999⟩⟩) (m := ⟨651, 79999⟩)
                    claim5Chunk090
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨651, 79999⟩, ⟨163, 19999⟩⟩) (m := ⟨1303, 159999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨651, 79999⟩, ⟨1303, 159999⟩⟩) (m := ⟨3539, 8399⟩)
                        claim5Chunk091
                        claim5Chunk092)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1303, 159999⟩, ⟨163, 19999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1303, 159999⟩, ⟨163, 19999⟩⟩) (m := ⟨2607, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1303, 159999⟩, ⟨2607, 319999⟩⟩) (m := ⟨5213, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1303, 159999⟩, ⟨5213, 639999⟩⟩) (m := ⟨417, 51199⟩)
                              claim5Chunk093
                              claim5Chunk094)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5213, 639999⟩, ⟨2607, 319999⟩⟩) (m := ⟨10427, 1279999⟩)
                              claim5Chunk095
                              claim5Chunk096))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2607, 319999⟩, ⟨163, 19999⟩⟩) (m := ⟨1043, 127999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2607, 319999⟩, ⟨1043, 127999⟩⟩) (m := ⟨10429, 1279999⟩)
                              claim5Chunk097
                              claim5Chunk098)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1043, 127999⟩, ⟨163, 19999⟩⟩) (m := ⟨10431, 1279999⟩)
                              claim5Chunk099
                              claim5Chunk100)))
                        claim5Chunk101)))))))
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 19999⟩, ⟨427, 49999⟩⟩) (m := ⟨167, 19999⟩)
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 19999⟩, ⟨167, 19999⟩⟩) (m := ⟨33, 3999⟩)
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 19999⟩, ⟨33, 3999⟩⟩) (m := ⟨41, 4999⟩)
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 19999⟩, ⟨41, 4999⟩⟩) (m := ⟨327, 39999⟩)
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 19999⟩, ⟨327, 39999⟩⟩) (m := ⟨653, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 19999⟩, ⟨653, 79999⟩⟩) (m := ⟨261, 31999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 19999⟩, ⟨261, 31999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨163, 19999⟩, ⟨261, 31999⟩⟩) (m := ⟨2609, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨163, 19999⟩, ⟨2609, 319999⟩⟩) (m := ⟨5217, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨163, 19999⟩, ⟨5217, 639999⟩⟩) (m := ⟨10433, 1279999⟩)
                              claim5Chunk102
                              claim5Chunk103)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5217, 639999⟩, ⟨2609, 319999⟩⟩) (m := ⟨2087, 255999⟩)
                              claim5Chunk104
                              claim5Chunk105))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2609, 319999⟩, ⟨261, 31999⟩⟩) (m := ⟨5219, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2609, 319999⟩, ⟨5219, 639999⟩⟩) (m := ⟨10437, 1279999⟩)
                              claim5Chunk106
                              claim5Chunk107)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5219, 639999⟩, ⟨261, 31999⟩⟩) (m := ⟨10439, 1279999⟩)
                              claim5Chunk108
                              claim5Chunk109)))
                        claim5Chunk110)
                      claim5Chunk111)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨653, 79999⟩, ⟨327, 39999⟩⟩) (m := ⟨1307, 159999⟩)
                      claim5Chunk112
                      claim5Chunk113))
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨327, 39999⟩, ⟨41, 4999⟩⟩) (m := ⟨131, 15999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨327, 39999⟩, ⟨131, 15999⟩⟩) (m := ⟨1309, 159999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨327, 39999⟩, ⟨1309, 159999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨327, 39999⟩, ⟨1309, 159999⟩⟩) (m := ⟨2617, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨327, 39999⟩, ⟨2617, 319999⟩⟩) (m := ⟨5233, 639999⟩)
                            claim5Chunk114
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5233, 639999⟩, ⟨2617, 319999⟩⟩) (m := ⟨10467, 1279999⟩)
                              claim5Chunk115
                              claim5Chunk116))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2617, 319999⟩, ⟨1309, 159999⟩⟩) (m := ⟨1047, 127999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2617, 319999⟩, ⟨1047, 127999⟩⟩) (m := ⟨10469, 1279999⟩)
                              claim5Chunk117
                              claim5Chunk118)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1047, 127999⟩, ⟨1309, 159999⟩⟩) (m := ⟨10471, 1279999⟩)
                              claim5Chunk119
                              claim5Chunk120)))
                        claim5Chunk121)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1309, 159999⟩, ⟨131, 15999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1309, 159999⟩, ⟨131, 15999⟩⟩) (m := ⟨2619, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1309, 159999⟩, ⟨2619, 319999⟩⟩) (m := ⟨5237, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1309, 159999⟩, ⟨5237, 639999⟩⟩) (m := ⟨10473, 1279999⟩)
                              claim5Chunk122
                              claim5Chunk123)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5237, 639999⟩, ⟨2619, 319999⟩⟩) (m := ⟨419, 51199⟩)
                              claim5Chunk124
                              claim5Chunk125))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2619, 319999⟩, ⟨131, 15999⟩⟩) (m := ⟨5239, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2619, 319999⟩, ⟨5239, 639999⟩⟩) (m := ⟨10477, 1279999⟩)
                              claim5Chunk126
                              claim5Chunk127)
                            claim5Chunk128))
                        claim5Chunk129))
                    claim5Chunk130))
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨41, 4999⟩, ⟨33, 3999⟩⟩) (m := ⟨329, 39999⟩)
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨41, 4999⟩, ⟨329, 39999⟩⟩) (m := ⟨657, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨41, 4999⟩, ⟨657, 79999⟩⟩) (m := ⟨1313, 159999⟩)
                      claim5Chunk131
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1313, 159999⟩, ⟨657, 79999⟩⟩) (m := ⟨3539, 8399⟩)
                        claim5Chunk132
                        (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1313, 159999⟩, ⟨657, 79999⟩⟩) (m := ⟨2627, 319999⟩)
                          claim5Chunk133
                          (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2627, 319999⟩, ⟨657, 79999⟩⟩) (m := ⟨1051, 127999⟩)
                            claim5Chunk134
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1051, 127999⟩, ⟨657, 79999⟩⟩) (m := ⟨10511, 1279999⟩)
                              claim5Chunk135
                              claim5Chunk136)))))
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨657, 79999⟩, ⟨329, 39999⟩⟩) (m := ⟨263, 31999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨657, 79999⟩, ⟨263, 31999⟩⟩) (m := ⟨3539, 8399⟩)
                        claim5Chunk137
                        (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨657, 79999⟩, ⟨263, 31999⟩⟩) (m := ⟨2629, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨657, 79999⟩, ⟨2629, 319999⟩⟩) (m := ⟨5257, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨657, 79999⟩, ⟨5257, 639999⟩⟩) (m := ⟨10513, 1279999⟩)
                              claim5Chunk138
                              claim5Chunk139)
                            claim5Chunk140)
                          claim5Chunk141))
                      claim5Chunk142))
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨329, 39999⟩, ⟨33, 3999⟩⟩) (m := ⟨659, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨329, 39999⟩, ⟨659, 79999⟩⟩) (m := ⟨1317, 159999⟩)
                      claim5Chunk143
                      claim5Chunk144)
                    claim5Chunk145)))
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨33, 3999⟩, ⟨167, 19999⟩⟩) (m := ⟨83, 9999⟩)
                claim5Chunk146
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨83, 9999⟩, ⟨167, 19999⟩⟩) (m := ⟨333, 39999⟩)
                  claim5Chunk147
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨333, 39999⟩, ⟨167, 19999⟩⟩) (m := ⟨667, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨333, 39999⟩, ⟨667, 79999⟩⟩) (m := ⟨1333, 159999⟩)
                      claim5Chunk148
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1333, 159999⟩, ⟨667, 79999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1333, 159999⟩, ⟨667, 79999⟩⟩) (m := ⟨2667, 319999⟩)
                          claim5Chunk149
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2667, 319999⟩, ⟨667, 79999⟩⟩) (m := ⟨1067, 127999⟩)
                            claim5Chunk150
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1067, 127999⟩, ⟨667, 79999⟩⟩) (m := ⟨10671, 1279999⟩)
                              claim5Chunk151
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10671, 1279999⟩, ⟨667, 79999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10671, 1279999⟩, ⟨667, 79999⟩⟩) (m := ⟨21343, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10671, 1279999⟩, ⟨21343, 2559999⟩⟩) (m := ⟨8537, 1023999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10671, 1279999⟩, ⟨8537, 1023999⟩⟩) (m := ⟨85369, 10239999⟩)
                                      claim5Chunk152
                                      claim5Chunk153)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8537, 1023999⟩, ⟨21343, 2559999⟩⟩) (m := ⟨85371, 10239999⟩)
                                      claim5Chunk154
                                      claim5Chunk155))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21343, 2559999⟩, ⟨667, 79999⟩⟩) (m := ⟨42687, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21343, 2559999⟩, ⟨42687, 5119999⟩⟩) (m := ⟨85373, 10239999⟩)
                                      claim5Chunk156
                                      claim5Chunk157)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42687, 5119999⟩, ⟨667, 79999⟩⟩) (m := ⟨683, 81919⟩)
                                      claim5Chunk158
                                      claim5Chunk159)))
                                claim5Chunk160))))
                        claim5Chunk161))
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨667, 79999⟩, ⟨167, 19999⟩⟩) (m := ⟨267, 31999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨667, 79999⟩, ⟨267, 31999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨667, 79999⟩, ⟨267, 31999⟩⟩) (m := ⟨2669, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨667, 79999⟩, ⟨2669, 319999⟩⟩) (m := ⟨5337, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨667, 79999⟩, ⟨5337, 639999⟩⟩) (m := ⟨10673, 1279999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨667, 79999⟩, ⟨10673, 1279999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨667, 79999⟩, ⟨10673, 1279999⟩⟩) (m := ⟨4269, 511999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨667, 79999⟩, ⟨4269, 511999⟩⟩) (m := ⟨42689, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨667, 79999⟩, ⟨42689, 5119999⟩⟩) (m := ⟨85377, 10239999⟩)
                                      claim5Chunk162
                                      claim5Chunk163)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42689, 5119999⟩, ⟨4269, 511999⟩⟩) (m := ⟨85379, 10239999⟩)
                                      claim5Chunk164
                                      claim5Chunk165))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4269, 511999⟩, ⟨10673, 1279999⟩⟩) (m := ⟨42691, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4269, 511999⟩, ⟨42691, 5119999⟩⟩) (m := ⟨85381, 10239999⟩)
                                      claim5Chunk166
                                      claim5Chunk167)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42691, 5119999⟩, ⟨10673, 1279999⟩⟩) (m := ⟨85383, 10239999⟩)
                                      claim5Chunk168
                                      claim5Chunk169)))
                                claim5Chunk170)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10673, 1279999⟩, ⟨5337, 639999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10673, 1279999⟩, ⟨5337, 639999⟩⟩) (m := ⟨21347, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10673, 1279999⟩, ⟨21347, 2559999⟩⟩) (m := ⟨42693, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10673, 1279999⟩, ⟨42693, 5119999⟩⟩) (m := ⟨17077, 2047999⟩)
                                      claim5Chunk171
                                      claim5Chunk172)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42693, 5119999⟩, ⟨21347, 2559999⟩⟩) (m := ⟨85387, 10239999⟩)
                                      claim5Chunk173
                                      claim5Chunk174))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21347, 2559999⟩, ⟨5337, 639999⟩⟩) (m := ⟨8539, 1023999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21347, 2559999⟩, ⟨8539, 1023999⟩⟩) (m := ⟨85389, 10239999⟩)
                                      claim5Chunk175
                                      claim5Chunk176)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8539, 1023999⟩, ⟨5337, 639999⟩⟩) (m := ⟨85391, 10239999⟩)
                                      claim5Chunk177
                                      claim5Chunk178)))
                                claim5Chunk179))
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5337, 639999⟩, ⟨2669, 319999⟩⟩) (m := ⟨427, 51199⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5337, 639999⟩, ⟨427, 51199⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5337, 639999⟩, ⟨427, 51199⟩⟩) (m := ⟨21349, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5337, 639999⟩, ⟨21349, 2559999⟩⟩) (m := ⟨42697, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5337, 639999⟩, ⟨42697, 5119999⟩⟩) (m := ⟨85393, 10239999⟩)
                                      claim5Chunk180
                                      claim5Chunk181)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42697, 5119999⟩, ⟨21349, 2559999⟩⟩) (m := ⟨17079, 2047999⟩)
                                      claim5Chunk182
                                      claim5Chunk183))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21349, 2559999⟩, ⟨427, 51199⟩⟩) (m := ⟨42699, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21349, 2559999⟩, ⟨42699, 5119999⟩⟩) (m := ⟨85397, 10239999⟩)
                                      claim5Chunk184
                                      claim5Chunk185)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42699, 5119999⟩, ⟨427, 51199⟩⟩) (m := ⟨85399, 10239999⟩)
                                      claim5Chunk186
                                      claim5Chunk187)))
                                claim5Chunk188)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨427, 51199⟩, ⟨2669, 319999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨427, 51199⟩, ⟨2669, 319999⟩⟩) (m := ⟨21351, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨427, 51199⟩, ⟨21351, 2559999⟩⟩) (m := ⟨42701, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨427, 51199⟩, ⟨42701, 5119999⟩⟩) (m := ⟨85401, 10239999⟩)
                                      claim5Chunk189
                                      claim5Chunk190)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42701, 5119999⟩, ⟨21351, 2559999⟩⟩) (m := ⟨85403, 10239999⟩)
                                      claim5Chunk191
                                      claim5Chunk192))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21351, 2559999⟩, ⟨2669, 319999⟩⟩) (m := ⟨42703, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21351, 2559999⟩, ⟨42703, 5119999⟩⟩) (m := ⟨17081, 2047999⟩)
                                      claim5Chunk193
                                      claim5Chunk194)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42703, 5119999⟩, ⟨2669, 319999⟩⟩) (m := ⟨85407, 10239999⟩)
                                      claim5Chunk195
                                      claim5Chunk196)))
                                claim5Chunk197)))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2669, 319999⟩, ⟨267, 31999⟩⟩) (m := ⟨5339, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2669, 319999⟩, ⟨5339, 639999⟩⟩) (m := ⟨10677, 1279999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2669, 319999⟩, ⟨10677, 1279999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2669, 319999⟩, ⟨10677, 1279999⟩⟩) (m := ⟨21353, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2669, 319999⟩, ⟨21353, 2559999⟩⟩) (m := ⟨8541, 1023999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2669, 319999⟩, ⟨8541, 1023999⟩⟩) (m := ⟨85409, 10239999⟩)
                                      claim5Chunk198
                                      claim5Chunk199)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8541, 1023999⟩, ⟨21353, 2559999⟩⟩) (m := ⟨85411, 10239999⟩)
                                      claim5Chunk200
                                      claim5Chunk201))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21353, 2559999⟩, ⟨10677, 1279999⟩⟩) (m := ⟨42707, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21353, 2559999⟩, ⟨42707, 5119999⟩⟩) (m := ⟨85413, 10239999⟩)
                                      claim5Chunk202
                                      claim5Chunk203)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42707, 5119999⟩, ⟨10677, 1279999⟩⟩) (m := ⟨17083, 2047999⟩)
                                      claim5Chunk204
                                      claim5Chunk205)))
                                claim5Chunk206)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10677, 1279999⟩, ⟨5339, 639999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10677, 1279999⟩, ⟨5339, 639999⟩⟩) (m := ⟨4271, 511999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10677, 1279999⟩, ⟨4271, 511999⟩⟩) (m := ⟨42709, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10677, 1279999⟩, ⟨42709, 5119999⟩⟩) (m := ⟨85417, 10239999⟩)
                                      claim5Chunk207
                                      claim5Chunk208)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42709, 5119999⟩, ⟨4271, 511999⟩⟩) (m := ⟨85419, 10239999⟩)
                                      claim5Chunk209
                                      claim5Chunk210))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4271, 511999⟩, ⟨5339, 639999⟩⟩) (m := ⟨42711, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4271, 511999⟩, ⟨42711, 5119999⟩⟩) (m := ⟨85421, 10239999⟩)
                                      claim5Chunk211
                                      claim5Chunk212)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42711, 5119999⟩, ⟨5339, 639999⟩⟩) (m := ⟨85423, 10239999⟩)
                                      claim5Chunk213
                                      claim5Chunk214)))
                                claim5Chunk215))
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5339, 639999⟩, ⟨267, 31999⟩⟩) (m := ⟨10679, 1279999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5339, 639999⟩, ⟨10679, 1279999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5339, 639999⟩, ⟨10679, 1279999⟩⟩) (m := ⟨21357, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5339, 639999⟩, ⟨21357, 2559999⟩⟩) (m := ⟨42713, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5339, 639999⟩, ⟨42713, 5119999⟩⟩) (m := ⟨3417, 409599⟩)
                                      claim5Chunk216
                                      claim5Chunk217)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42713, 5119999⟩, ⟨21357, 2559999⟩⟩) (m := ⟨85427, 10239999⟩)
                                      claim5Chunk218
                                      claim5Chunk219))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21357, 2559999⟩, ⟨10679, 1279999⟩⟩) (m := ⟨8543, 1023999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21357, 2559999⟩, ⟨8543, 1023999⟩⟩) (m := ⟨85429, 10239999⟩)
                                      claim5Chunk220
                                      claim5Chunk221)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8543, 1023999⟩, ⟨10679, 1279999⟩⟩) (m := ⟨85431, 10239999⟩)
                                      claim5Chunk222
                                      claim5Chunk223)))
                                claim5Chunk224)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10679, 1279999⟩, ⟨267, 31999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10679, 1279999⟩, ⟨267, 31999⟩⟩) (m := ⟨21359, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10679, 1279999⟩, ⟨21359, 2559999⟩⟩) (m := ⟨42717, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10679, 1279999⟩, ⟨42717, 5119999⟩⟩) (m := ⟨85433, 10239999⟩)
                                      claim5Chunk225
                                      claim5Chunk226)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42717, 5119999⟩, ⟨21359, 2559999⟩⟩) (m := ⟨17087, 2047999⟩)
                                      claim5Chunk227
                                      claim5Chunk228))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21359, 2559999⟩, ⟨267, 31999⟩⟩) (m := ⟨42719, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21359, 2559999⟩, ⟨42719, 5119999⟩⟩) (m := ⟨85437, 10239999⟩)
                                      claim5Chunk229
                                      claim5Chunk230)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42719, 5119999⟩, ⟨267, 31999⟩⟩) (m := ⟨85439, 10239999⟩)
                                      claim5Chunk231
                                      claim5Chunk232)))
                                claim5Chunk233))))
                        claim5Chunk234)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨267, 31999⟩, ⟨167, 19999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨267, 31999⟩, ⟨167, 19999⟩⟩) (m := ⟨2671, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨267, 31999⟩, ⟨2671, 319999⟩⟩) (m := ⟨5341, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨267, 31999⟩, ⟨5341, 639999⟩⟩) (m := ⟨10681, 1279999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨267, 31999⟩, ⟨10681, 1279999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨267, 31999⟩, ⟨10681, 1279999⟩⟩) (m := ⟨21361, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨267, 31999⟩, ⟨21361, 2559999⟩⟩) (m := ⟨42721, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨267, 31999⟩, ⟨42721, 5119999⟩⟩) (m := ⟨85441, 10239999⟩)
                                      claim5Chunk235
                                      claim5Chunk236)
                                    claim5Chunk237)
                                  claim5Chunk238)
                                claim5Chunk239)
                              claim5Chunk240)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5341, 639999⟩, ⟨2671, 319999⟩⟩) (m := ⟨10683, 1279999⟩)
                              claim5Chunk241
                              claim5Chunk242))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2671, 319999⟩, ⟨167, 19999⟩⟩) (m := ⟨5343, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2671, 319999⟩, ⟨5343, 639999⟩⟩) (m := ⟨2137, 255999⟩)
                              claim5Chunk243
                              claim5Chunk244)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5343, 639999⟩, ⟨167, 19999⟩⟩) (m := ⟨10687, 1279999⟩)
                              claim5Chunk245
                              claim5Chunk246)))
                        claim5Chunk247))))))
            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨167, 19999⟩, ⟨427, 49999⟩⟩) (m := ⟨169, 19999⟩)
              (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨167, 19999⟩, ⟨169, 19999⟩⟩) (m := ⟨21, 2499⟩)
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨167, 19999⟩, ⟨21, 2499⟩⟩) (m := ⟨67, 7999⟩)
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨167, 19999⟩, ⟨67, 7999⟩⟩) (m := ⟨669, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨167, 19999⟩, ⟨669, 79999⟩⟩) (m := ⟨1337, 159999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨167, 19999⟩, ⟨1337, 159999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨167, 19999⟩, ⟨1337, 159999⟩⟩) (m := ⟨2673, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨167, 19999⟩, ⟨2673, 319999⟩⟩) (m := ⟨1069, 127999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨167, 19999⟩, ⟨1069, 127999⟩⟩) (m := ⟨10689, 1279999⟩)
                              claim5Chunk248
                              claim5Chunk249)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1069, 127999⟩, ⟨2673, 319999⟩⟩) (m := ⟨10691, 1279999⟩)
                              claim5Chunk250
                              claim5Chunk251))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2673, 319999⟩, ⟨1337, 159999⟩⟩) (m := ⟨5347, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2673, 319999⟩, ⟨5347, 639999⟩⟩) (m := ⟨10693, 1279999⟩)
                              claim5Chunk252
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10693, 1279999⟩, ⟨5347, 639999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10693, 1279999⟩, ⟨5347, 639999⟩⟩) (m := ⟨21387, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10693, 1279999⟩, ⟨21387, 2559999⟩⟩) (m := ⟨42773, 5119999⟩)
                                    claim5Chunk253
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42773, 5119999⟩, ⟨21387, 2559999⟩⟩) (m := ⟨85547, 10239999⟩)
                                      claim5Chunk254
                                      claim5Chunk255))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21387, 2559999⟩, ⟨5347, 639999⟩⟩) (m := ⟨1711, 204799⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21387, 2559999⟩, ⟨1711, 204799⟩⟩) (m := ⟨85549, 10239999⟩)
                                      claim5Chunk256
                                      claim5Chunk257)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨1711, 204799⟩, ⟨5347, 639999⟩⟩) (m := ⟨85551, 10239999⟩)
                                      claim5Chunk258
                                      claim5Chunk259)))
                                claim5Chunk260))
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5347, 639999⟩, ⟨1337, 159999⟩⟩) (m := ⟨2139, 255999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5347, 639999⟩, ⟨2139, 255999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5347, 639999⟩, ⟨2139, 255999⟩⟩) (m := ⟨21389, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5347, 639999⟩, ⟨21389, 2559999⟩⟩) (m := ⟨42777, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5347, 639999⟩, ⟨42777, 5119999⟩⟩) (m := ⟨85553, 10239999⟩)
                                      claim5Chunk261
                                      claim5Chunk262)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42777, 5119999⟩, ⟨21389, 2559999⟩⟩) (m := ⟨17111, 2047999⟩)
                                      claim5Chunk263
                                      claim5Chunk264))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21389, 2559999⟩, ⟨2139, 255999⟩⟩) (m := ⟨42779, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21389, 2559999⟩, ⟨42779, 5119999⟩⟩) (m := ⟨85557, 10239999⟩)
                                      claim5Chunk265
                                      claim5Chunk266)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42779, 5119999⟩, ⟨2139, 255999⟩⟩) (m := ⟨85559, 10239999⟩)
                                      claim5Chunk267
                                      claim5Chunk268)))
                                claim5Chunk269)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2139, 255999⟩, ⟨1337, 159999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2139, 255999⟩, ⟨1337, 159999⟩⟩) (m := ⟨21391, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2139, 255999⟩, ⟨21391, 2559999⟩⟩) (m := ⟨42781, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2139, 255999⟩, ⟨42781, 5119999⟩⟩) (m := ⟨85561, 10239999⟩)
                                      claim5Chunk270
                                      claim5Chunk271)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42781, 5119999⟩, ⟨21391, 2559999⟩⟩) (m := ⟨85563, 10239999⟩)
                                      claim5Chunk272
                                      claim5Chunk273))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21391, 2559999⟩, ⟨1337, 159999⟩⟩) (m := ⟨42783, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21391, 2559999⟩, ⟨42783, 5119999⟩⟩) (m := ⟨17113, 2047999⟩)
                                      claim5Chunk274
                                      claim5Chunk275)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42783, 5119999⟩, ⟨1337, 159999⟩⟩) (m := ⟨85567, 10239999⟩)
                                      claim5Chunk276
                                      claim5Chunk277)))
                                claim5Chunk278))))
                        claim5Chunk279)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1337, 159999⟩, ⟨669, 79999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1337, 159999⟩, ⟨669, 79999⟩⟩) (m := ⟨107, 12799⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1337, 159999⟩, ⟨107, 12799⟩⟩) (m := ⟨5349, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1337, 159999⟩, ⟨5349, 639999⟩⟩) (m := ⟨10697, 1279999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1337, 159999⟩, ⟨10697, 1279999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨1337, 159999⟩, ⟨10697, 1279999⟩⟩) (m := ⟨21393, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨1337, 159999⟩, ⟨21393, 2559999⟩⟩) (m := ⟨8557, 1023999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨1337, 159999⟩, ⟨8557, 1023999⟩⟩) (m := ⟨85569, 10239999⟩)
                                      claim5Chunk280
                                      claim5Chunk281)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8557, 1023999⟩, ⟨21393, 2559999⟩⟩) (m := ⟨85571, 10239999⟩)
                                      claim5Chunk282
                                      claim5Chunk283))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21393, 2559999⟩, ⟨10697, 1279999⟩⟩) (m := ⟨42787, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21393, 2559999⟩, ⟨42787, 5119999⟩⟩) (m := ⟨85573, 10239999⟩)
                                      claim5Chunk284
                                      claim5Chunk285)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42787, 5119999⟩, ⟨10697, 1279999⟩⟩) (m := ⟨3423, 409599⟩)
                                      claim5Chunk286
                                      claim5Chunk287)))
                                claim5Chunk288)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10697, 1279999⟩, ⟨5349, 639999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10697, 1279999⟩, ⟨5349, 639999⟩⟩) (m := ⟨4279, 511999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10697, 1279999⟩, ⟨4279, 511999⟩⟩) (m := ⟨42789, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10697, 1279999⟩, ⟨42789, 5119999⟩⟩) (m := ⟨85577, 10239999⟩)
                                      claim5Chunk289
                                      claim5Chunk290)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42789, 5119999⟩, ⟨4279, 511999⟩⟩) (m := ⟨85579, 10239999⟩)
                                      claim5Chunk291
                                      claim5Chunk292))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4279, 511999⟩, ⟨5349, 639999⟩⟩) (m := ⟨42791, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4279, 511999⟩, ⟨42791, 5119999⟩⟩) (m := ⟨85581, 10239999⟩)
                                      claim5Chunk293
                                      claim5Chunk294)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42791, 5119999⟩, ⟨5349, 639999⟩⟩) (m := ⟨85583, 10239999⟩)
                                      claim5Chunk295
                                      claim5Chunk296)))
                                claim5Chunk297))
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5349, 639999⟩, ⟨107, 12799⟩⟩) (m := ⟨10699, 1279999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5349, 639999⟩, ⟨10699, 1279999⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5349, 639999⟩, ⟨10699, 1279999⟩⟩) (m := ⟨21397, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5349, 639999⟩, ⟨21397, 2559999⟩⟩) (m := ⟨42793, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5349, 639999⟩, ⟨42793, 5119999⟩⟩) (m := ⟨17117, 2047999⟩)
                                      claim5Chunk298
                                      claim5Chunk299)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42793, 5119999⟩, ⟨21397, 2559999⟩⟩) (m := ⟨85587, 10239999⟩)
                                      claim5Chunk300
                                      claim5Chunk301))
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21397, 2559999⟩, ⟨10699, 1279999⟩⟩) (m := ⟨8559, 1023999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21397, 2559999⟩, ⟨8559, 1023999⟩⟩) (m := ⟨85589, 10239999⟩)
                                      claim5Chunk302
                                      claim5Chunk303)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8559, 1023999⟩, ⟨10699, 1279999⟩⟩) (m := ⟨85591, 10239999⟩)
                                      claim5Chunk304
                                      claim5Chunk305)))
                                claim5Chunk306)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10699, 1279999⟩, ⟨107, 12799⟩⟩) (m := ⟨7067, 16799⟩)
                                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10699, 1279999⟩, ⟨107, 12799⟩⟩) (m := ⟨21399, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10699, 1279999⟩, ⟨21399, 2559999⟩⟩) (m := ⟨42797, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10699, 1279999⟩, ⟨42797, 5119999⟩⟩) (m := ⟨85593, 10239999⟩)
                                      claim5Chunk307
                                      claim5Chunk308)
                                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42797, 5119999⟩, ⟨21399, 2559999⟩⟩) (m := ⟨17119, 2047999⟩)
                                      claim5Chunk309
                                      claim5Chunk310))
                                  claim5Chunk311)
                                claim5Chunk312)))
                          claim5Chunk313)
                        claim5Chunk314))
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨669, 79999⟩, ⟨67, 7999⟩⟩) (m := ⟨1339, 159999⟩)
                      claim5Chunk315
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1339, 159999⟩, ⟨67, 7999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1339, 159999⟩, ⟨67, 7999⟩⟩) (m := ⟨2679, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1339, 159999⟩, ⟨2679, 319999⟩⟩) (m := ⟨5357, 639999⟩)
                            claim5Chunk316
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5357, 639999⟩, ⟨2679, 319999⟩⟩) (m := ⟨2143, 255999⟩)
                              claim5Chunk317
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2143, 255999⟩, ⟨2679, 319999⟩⟩) (m := ⟨7067, 16799⟩)
                                claim5Chunk318
                                (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2143, 255999⟩, ⟨2679, 319999⟩⟩) (m := ⟨21431, 2559999⟩)
                                  claim5Chunk319
                                  (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21431, 2559999⟩, ⟨2679, 319999⟩⟩) (m := ⟨42863, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21431, 2559999⟩, ⟨42863, 5119999⟩⟩) (m := ⟨3429, 409599⟩)
                                      claim5Chunk320
                                      claim5Chunk321)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42863, 5119999⟩, ⟨2679, 319999⟩⟩) (m := ⟨85727, 10239999⟩)
                                      claim5Chunk322
                                      claim5Chunk323))))))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2679, 319999⟩, ⟨67, 7999⟩⟩) (m := ⟨5359, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2679, 319999⟩, ⟨5359, 639999⟩⟩) (m := ⟨10717, 1279999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2679, 319999⟩, ⟨10717, 1279999⟩⟩) (m := ⟨7067, 16799⟩)
                                claim5Chunk324
                                (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2679, 319999⟩, ⟨10717, 1279999⟩⟩) (m := ⟨21433, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2679, 319999⟩, ⟨21433, 2559999⟩⟩) (m := ⟨8573, 1023999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2679, 319999⟩, ⟨8573, 1023999⟩⟩) (m := ⟨85729, 10239999⟩)
                                      claim5Chunk325
                                      claim5Chunk326)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨8573, 1023999⟩, ⟨21433, 2559999⟩⟩) (m := ⟨85731, 10239999⟩)
                                      claim5Chunk327
                                      claim5Chunk328))
                                  (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21433, 2559999⟩, ⟨10717, 1279999⟩⟩) (m := ⟨42867, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21433, 2559999⟩, ⟨42867, 5119999⟩⟩) (m := ⟨85733, 10239999⟩)
                                      claim5Chunk329
                                      claim5Chunk330)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42867, 5119999⟩, ⟨10717, 1279999⟩⟩) (m := ⟨17147, 2047999⟩)
                                      claim5Chunk331
                                      claim5Chunk332))))
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10717, 1279999⟩, ⟨5359, 639999⟩⟩) (m := ⟨7067, 16799⟩)
                                claim5Chunk333
                                (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10717, 1279999⟩, ⟨5359, 639999⟩⟩) (m := ⟨4287, 511999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10717, 1279999⟩, ⟨4287, 511999⟩⟩) (m := ⟨42869, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10717, 1279999⟩, ⟨42869, 5119999⟩⟩) (m := ⟨85737, 10239999⟩)
                                      claim5Chunk334
                                      claim5Chunk335)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42869, 5119999⟩, ⟨4287, 511999⟩⟩) (m := ⟨85739, 10239999⟩)
                                      claim5Chunk336
                                      claim5Chunk337))
                                  (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨4287, 511999⟩, ⟨5359, 639999⟩⟩) (m := ⟨42871, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨4287, 511999⟩, ⟨42871, 5119999⟩⟩) (m := ⟨85741, 10239999⟩)
                                      claim5Chunk338
                                      claim5Chunk339)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42871, 5119999⟩, ⟨5359, 639999⟩⟩) (m := ⟨85743, 10239999⟩)
                                      claim5Chunk340
                                      claim5Chunk341)))))
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5359, 639999⟩, ⟨67, 7999⟩⟩) (m := ⟨10719, 1279999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5359, 639999⟩, ⟨10719, 1279999⟩⟩) (m := ⟨7067, 16799⟩)
                                claim5Chunk342
                                (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5359, 639999⟩, ⟨10719, 1279999⟩⟩) (m := ⟨21437, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5359, 639999⟩, ⟨21437, 2559999⟩⟩) (m := ⟨42873, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5359, 639999⟩, ⟨42873, 5119999⟩⟩) (m := ⟨17149, 2047999⟩)
                                      claim5Chunk343
                                      claim5Chunk344)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42873, 5119999⟩, ⟨21437, 2559999⟩⟩) (m := ⟨85747, 10239999⟩)
                                      claim5Chunk345
                                      claim5Chunk346))
                                  (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21437, 2559999⟩, ⟨10719, 1279999⟩⟩) (m := ⟨343, 40959⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21437, 2559999⟩, ⟨343, 40959⟩⟩) (m := ⟨85749, 10239999⟩)
                                      claim5Chunk347
                                      claim5Chunk348)
                                    claim5Chunk349)))
                              claim5Chunk350)))
                        claim5Chunk351)))
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨67, 7999⟩, ⟨21, 2499⟩⟩) (m := ⟨671, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨67, 7999⟩, ⟨671, 79999⟩⟩) (m := ⟨1341, 159999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨67, 7999⟩, ⟨1341, 159999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨67, 7999⟩, ⟨1341, 159999⟩⟩) (m := ⟨2681, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨67, 7999⟩, ⟨2681, 319999⟩⟩) (m := ⟨5361, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨67, 7999⟩, ⟨5361, 639999⟩⟩) (m := ⟨10721, 1279999⟩)
                              claim5Chunk352
                              claim5Chunk353)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5361, 639999⟩, ⟨2681, 319999⟩⟩) (m := ⟨10723, 1279999⟩)
                              claim5Chunk354
                              claim5Chunk355))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2681, 319999⟩, ⟨1341, 159999⟩⟩) (m := ⟨5363, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2681, 319999⟩, ⟨5363, 639999⟩⟩) (m := ⟨429, 51199⟩)
                              claim5Chunk356
                              claim5Chunk357)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5363, 639999⟩, ⟨1341, 159999⟩⟩) (m := ⟨10727, 1279999⟩)
                              claim5Chunk358
                              claim5Chunk359)))
                        claim5Chunk360)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1341, 159999⟩, ⟨671, 79999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1341, 159999⟩, ⟨671, 79999⟩⟩) (m := ⟨2683, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1341, 159999⟩, ⟨2683, 319999⟩⟩) (m := ⟨1073, 127999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1341, 159999⟩, ⟨1073, 127999⟩⟩) (m := ⟨10729, 1279999⟩)
                              claim5Chunk361
                              claim5Chunk362)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1073, 127999⟩, ⟨2683, 319999⟩⟩) (m := ⟨10731, 1279999⟩)
                              claim5Chunk363
                              claim5Chunk364))
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2683, 319999⟩, ⟨671, 79999⟩⟩) (m := ⟨5367, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2683, 319999⟩, ⟨5367, 639999⟩⟩) (m := ⟨10733, 1279999⟩)
                              claim5Chunk365
                              claim5Chunk366)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5367, 639999⟩, ⟨671, 79999⟩⟩) (m := ⟨2147, 255999⟩)
                              claim5Chunk367
                              claim5Chunk368)))
                        claim5Chunk369))
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨671, 79999⟩, ⟨21, 2499⟩⟩) (m := ⟨1343, 159999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨671, 79999⟩, ⟨1343, 159999⟩⟩) (m := ⟨3539, 8399⟩)
                        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨671, 79999⟩, ⟨1343, 159999⟩⟩) (m := ⟨537, 63999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨671, 79999⟩, ⟨537, 63999⟩⟩) (m := ⟨5369, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨671, 79999⟩, ⟨5369, 639999⟩⟩) (m := ⟨10737, 1279999⟩)
                              claim5Chunk370
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10737, 1279999⟩, ⟨5369, 639999⟩⟩) (m := ⟨7067, 16799⟩)
                                claim5Chunk371
                                (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10737, 1279999⟩, ⟨5369, 639999⟩⟩) (m := ⟨859, 102399⟩)
                                  claim5Chunk372
                                  (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨859, 102399⟩, ⟨5369, 639999⟩⟩) (m := ⟨42951, 5119999⟩)
                                    claim5Chunk373
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42951, 5119999⟩, ⟨5369, 639999⟩⟩) (m := ⟨85903, 10239999⟩)
                                      claim5Chunk374
                                      claim5Chunk375)))))
                            (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5369, 639999⟩, ⟨537, 63999⟩⟩) (m := ⟨10739, 1279999⟩)
                              (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5369, 639999⟩, ⟨10739, 1279999⟩⟩) (m := ⟨7067, 16799⟩)
                                claim5Chunk376
                                (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5369, 639999⟩, ⟨10739, 1279999⟩⟩) (m := ⟨21477, 2559999⟩)
                                  (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5369, 639999⟩, ⟨21477, 2559999⟩⟩) (m := ⟨42953, 5119999⟩)
                                    (Box.Holds.joinScale (b := ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5369, 639999⟩, ⟨42953, 5119999⟩⟩) (m := ⟨17181, 2047999⟩)
                                      claim5Chunk377
                                      claim5Chunk378)
                                    claim5Chunk379)
                                  claim5Chunk380))
                              claim5Chunk381))
                          claim5Chunk382)
                        claim5Chunk383)
                      claim5Chunk384)))
                (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨21, 2499⟩, ⟨169, 19999⟩⟩) (m := ⟨337, 39999⟩)
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨21, 2499⟩, ⟨337, 39999⟩⟩) (m := ⟨673, 79999⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨21, 2499⟩, ⟨673, 79999⟩⟩) (m := ⟨269, 31999⟩)
                      claim5Chunk385
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨269, 31999⟩, ⟨673, 79999⟩⟩) (m := ⟨3539, 8399⟩)
                        claim5Chunk386
                        (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨269, 31999⟩, ⟨673, 79999⟩⟩) (m := ⟨2691, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨269, 31999⟩, ⟨2691, 319999⟩⟩) (m := ⟨5381, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨269, 31999⟩, ⟨5381, 639999⟩⟩) (m := ⟨10761, 1279999⟩)
                              claim5Chunk387
                              claim5Chunk388)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5381, 639999⟩, ⟨2691, 319999⟩⟩) (m := ⟨10763, 1279999⟩)
                              claim5Chunk389
                              claim5Chunk390))
                          (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2691, 319999⟩, ⟨673, 79999⟩⟩) (m := ⟨5383, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2691, 319999⟩, ⟨5383, 639999⟩⟩) (m := ⟨2153, 255999⟩)
                              claim5Chunk391
                              claim5Chunk392)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5383, 639999⟩, ⟨673, 79999⟩⟩) (m := ⟨10767, 1279999⟩)
                              claim5Chunk393
                              claim5Chunk394)))))
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨673, 79999⟩, ⟨337, 39999⟩⟩) (m := ⟨1347, 159999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨673, 79999⟩, ⟨1347, 159999⟩⟩) (m := ⟨3539, 8399⟩)
                        claim5Chunk395
                        (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨673, 79999⟩, ⟨1347, 159999⟩⟩) (m := ⟨2693, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨673, 79999⟩, ⟨2693, 319999⟩⟩) (m := ⟨1077, 127999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨673, 79999⟩, ⟨1077, 127999⟩⟩) (m := ⟨10769, 1279999⟩)
                              claim5Chunk396
                              claim5Chunk397)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1077, 127999⟩, ⟨2693, 319999⟩⟩) (m := ⟨10771, 1279999⟩)
                              claim5Chunk398
                              claim5Chunk399))
                          (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2693, 319999⟩, ⟨1347, 159999⟩⟩) (m := ⟨5387, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2693, 319999⟩, ⟨5387, 639999⟩⟩) (m := ⟨10773, 1279999⟩)
                              claim5Chunk400
                              claim5Chunk401)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5387, 639999⟩, ⟨1347, 159999⟩⟩) (m := ⟨431, 51199⟩)
                              claim5Chunk402
                              claim5Chunk403))))
                      claim5Chunk404))
                  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨337, 39999⟩, ⟨169, 19999⟩⟩) (m := ⟨27, 3199⟩)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨337, 39999⟩, ⟨27, 3199⟩⟩) (m := ⟨1349, 159999⟩)
                      claim5Chunk405
                      claim5Chunk406)
                    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨27, 3199⟩, ⟨169, 19999⟩⟩) (m := ⟨1351, 159999⟩)
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨27, 3199⟩, ⟨1351, 159999⟩⟩) (m := ⟨3539, 8399⟩)
                        claim5Chunk407
                        (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨27, 3199⟩, ⟨1351, 159999⟩⟩) (m := ⟨2701, 319999⟩)
                          claim5Chunk408
                          (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2701, 319999⟩, ⟨1351, 159999⟩⟩) (m := ⟨5403, 639999⟩)
                            claim5Chunk409
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5403, 639999⟩, ⟨1351, 159999⟩⟩) (m := ⟨10807, 1279999⟩)
                              claim5Chunk410
                              claim5Chunk411))))
                      (Box.Holds.joinCutoff (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1351, 159999⟩, ⟨169, 19999⟩⟩) (m := ⟨3539, 8399⟩)
                        claim5Chunk412
                        (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1351, 159999⟩, ⟨169, 19999⟩⟩) (m := ⟨2703, 319999⟩)
                          (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1351, 159999⟩, ⟨2703, 319999⟩⟩) (m := ⟨1081, 127999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1351, 159999⟩, ⟨1081, 127999⟩⟩) (m := ⟨10809, 1279999⟩)
                              claim5Chunk413
                              claim5Chunk414)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1081, 127999⟩, ⟨2703, 319999⟩⟩) (m := ⟨10811, 1279999⟩)
                              claim5Chunk415
                              claim5Chunk416))
                          (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2703, 319999⟩, ⟨169, 19999⟩⟩) (m := ⟨5407, 639999⟩)
                            (Box.Holds.joinScale (b := ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2703, 319999⟩, ⟨5407, 639999⟩⟩) (m := ⟨10813, 1279999⟩)
                              claim5Chunk417
                              claim5Chunk418)
                            claim5Chunk419)))))))
              claim5Chunk420))))))

theorem claim7Cover : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 1999⟩, ⟨3, 69⟩⟩ .seven :=
  (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 1999⟩, ⟨3, 69⟩⟩) (m := ⟨257, 9999⟩)
    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 1999⟩, ⟨257, 9999⟩⟩) (m := ⟨171, 9999⟩)
      (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 1999⟩, ⟨171, 9999⟩⟩) (m := ⟨8, 624⟩)
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 1999⟩, ⟨8, 624⟩⟩) (m := ⟨213, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 1999⟩, ⟨213, 19999⟩⟩) (m := ⟨191, 19999⟩)
            claim7Chunk000
            claim7Chunk001)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨213, 19999⟩, ⟨8, 624⟩⟩) (m := ⟨117, 9999⟩)
            claim7Chunk002
            claim7Chunk003))
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨8, 624⟩, ⟨171, 9999⟩⟩) (m := ⟨299, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨8, 624⟩, ⟨299, 19999⟩⟩) (m := ⟨277, 19999⟩)
            claim7Chunk004
            claim7Chunk005)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨299, 19999⟩, ⟨171, 9999⟩⟩) (m := ⟨2, 124⟩)
            claim7Chunk006
            claim7Chunk007)))
      (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨171, 9999⟩, ⟨257, 9999⟩⟩) (m := ⟨107, 4999⟩)
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨171, 9999⟩, ⟨107, 4999⟩⟩) (m := ⟨77, 3999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨171, 9999⟩, ⟨77, 3999⟩⟩) (m := ⟨363, 19999⟩)
            claim7Chunk008
            claim7Chunk009)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨77, 3999⟩, ⟨107, 4999⟩⟩) (m := ⟨203, 9999⟩)
            claim7Chunk010
            claim7Chunk011))
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨107, 4999⟩, ⟨257, 9999⟩⟩) (m := ⟨471, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨107, 4999⟩, ⟨471, 19999⟩⟩) (m := ⟨449, 19999⟩)
            claim7Chunk012
            claim7Chunk013)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨471, 19999⟩, ⟨257, 9999⟩⟩) (m := ⟨123, 4999⟩)
            claim7Chunk014
            claim7Chunk015))))
    (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨257, 9999⟩, ⟨3, 69⟩⟩) (m := ⟨343, 9999⟩)
      (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨257, 9999⟩, ⟨343, 9999⟩⟩) (m := ⟨3, 99⟩)
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨257, 9999⟩, ⟨3, 99⟩⟩) (m := ⟨557, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨257, 9999⟩, ⟨557, 19999⟩⟩) (m := ⟨107, 3999⟩)
            claim7Chunk016
            claim7Chunk017)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨557, 19999⟩, ⟨3, 99⟩⟩) (m := ⟨289, 9999⟩)
            claim7Chunk018
            claim7Chunk019))
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨3, 99⟩, ⟨343, 9999⟩⟩) (m := ⟨643, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨3, 99⟩, ⟨643, 19999⟩⟩) (m := ⟨621, 19999⟩)
            claim7Chunk020
            claim7Chunk021)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨643, 19999⟩, ⟨343, 9999⟩⟩) (m := ⟨83, 2499⟩)
            claim7Chunk022
            claim7Chunk023)))
      (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨343, 9999⟩, ⟨3, 69⟩⟩) (m := ⟨193, 4999⟩)
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨343, 9999⟩, ⟨193, 4999⟩⟩) (m := ⟨729, 19999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨343, 9999⟩, ⟨729, 19999⟩⟩) (m := ⟨707, 19999⟩)
            claim7Chunk024
            claim7Chunk025)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨729, 19999⟩, ⟨193, 4999⟩⟩) (m := ⟨3, 79⟩)
            claim7Chunk026
            claim7Chunk027))
        (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨193, 4999⟩, ⟨3, 69⟩⟩) (m := ⟨163, 3999⟩)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨193, 4999⟩, ⟨163, 3999⟩⟩) (m := ⟨793, 19999⟩)
            claim7Chunk028
            claim7Chunk029)
          (Box.Holds.joinScale (b := ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 3999⟩, ⟨3, 69⟩⟩) (m := ⟨209, 4999⟩)
            claim7Chunk030
            claim7Chunk031)))))

end Erdos361.Certificates.Row23Windows
