module

public import Supplement.SelectedHistogramPrimePart21Data
public import Supplement.SelectedHistogramTrialBlocks
public import Supplement.SelectedHistogramSparseDecode
public import Supplement.SelectedHistogramPartStream

/-! Mask and interval proofs for every count bin intersecting physical part 21. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PrimePart21

open Sarkozy.RecordInduction.Selected.StagePrice.HistLogs

def layout : PrimeLayout := ⟨21, 3298, 175, 23170, rows⟩

def bins : List ℕ := layout.bins

def labels (j : ℕ) : List ℕ := Masks.sparseDecode (layout.start j) (rows j)

private theorem labels_eq : labels = layout.labels := funext fun j => Masks.sparseDecode_eq (layout.start j) (rows j)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def trialBlock0 : BitSieve.TrialBlock 3 256 := ⟨[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257],by decide +kernel⟩

def trialBlock1 : BitSieve.TrialBlock 259 256 := ⟨[263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
  457, 461, 463, 467, 479, 487, 491, 499, 503, 509],by decide +kernel⟩

def trialBlock2 : BitSieve.TrialBlock 515 256 := ⟨[521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
  733, 739, 743, 751, 757, 761, 769],by decide +kernel⟩

def trialBlock3 : BitSieve.TrialBlock 771 256 := ⟨[773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881,
  883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
  1009, 1013, 1019, 1021],by decide +kernel⟩

def trialBlock4 : BitSieve.TrialBlock 1027 256 := ⟨[1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123,
  1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
  1259, 1277, 1279],by decide +kernel⟩

def trialBlock5 : BitSieve.TrialBlock 1283 256 := ⟨[1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409,
  1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
  1511, 1523, 1531],by decide +kernel⟩

def trialBlock6 : BitSieve.TrialBlock 1539 256 := ⟨[1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627,
  1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759,
  1777, 1783, 1787, 1789],by decide +kernel⟩

def trialBlock7 : BitSieve.TrialBlock 1795 256 := ⟨[1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
  1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039],by decide +kernel⟩

def trialBlock8 : BitSieve.TrialBlock 2051 256 := ⟨[2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153,
  2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293,
  2297],by decide +kernel⟩

def trialBlock9 : BitSieve.TrialBlock 2307 256 := ⟨[2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411,
  2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551,
  2557],by decide +kernel⟩

def trialBlock10 : BitSieve.TrialBlock 2563 256 := ⟨[2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689,
  2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797,
  2801, 2803],by decide +kernel⟩

def trialBlock11 : BitSieve.TrialBlock 2819 256 := ⟨[2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953,
  2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067],by decide +kernel⟩

def trialBlock12 : BitSieve.TrialBlock 3075 256 := ⟨[3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217,
  3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329],by decide +kernel⟩

def trialBlock13 : BitSieve.TrialBlock 3331 256 := ⟨[3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463,
  3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581,
  3583],by decide +kernel⟩

def trialBlock14 : BitSieve.TrialBlock 3587 256 := ⟨[3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709,
  3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833],by decide +kernel⟩

def trialBlock15 : BitSieve.TrialBlock 3843 256 := ⟨[3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947,
  3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093],by decide +kernel⟩

def trialBlock16 : BitSieve.TrialBlock 4099 256 := ⟨[4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
  4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349],by decide +kernel⟩

def trialBlock17 : BitSieve.TrialBlock 4355 256 := ⟨[4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493,
  4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603],by decide +kernel⟩

def trialBlock18 : BitSieve.TrialBlock 4611 256 := ⟨[4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733,
  4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861],by decide +kernel⟩

def trialBlock19 : BitSieve.TrialBlock 4867 256 := ⟨[4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987,
  4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107,
  5113, 5119],by decide +kernel⟩

def trialBlock20 : BitSieve.TrialBlock 5123 256 := ⟨[5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281,
  5297, 5303, 5309, 5323, 5333, 5347, 5351],by decide +kernel⟩

def trialBlock21 : BitSieve.TrialBlock 5379 256 := ⟨[5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479,
  5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623],by decide +kernel⟩

def trialBlock22 : BitSieve.TrialBlock 5635 256 := ⟨[5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741,
  5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861,
  5867, 5869, 5879, 5881],by decide +kernel⟩

def trialBlock23 : BitSieve.TrialBlock 5891 256 := ⟨[5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067,
  6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143],by decide +kernel⟩

def trialBlock24 : BitSieve.TrialBlock 6147 256 := ⟨[6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277,
  6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389,
  6397],by decide +kernel⟩

def trialBlock25 : BitSieve.TrialBlock 6403 256 := ⟨[6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571,
  6577, 6581, 6599, 6607, 6619, 6637, 6653],by decide +kernel⟩

def trialBlock26 : BitSieve.TrialBlock 6659 256 := ⟨[6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781,
  6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911],by decide +kernel⟩

def trialBlock27 : BitSieve.TrialBlock 6915 256 := ⟨[6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039,
  7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159],by decide +kernel⟩

def trialBlock28 : BitSieve.TrialBlock 7171 256 := ⟨[7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309,
  7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417],by decide +kernel⟩

def trialBlock29 : BitSieve.TrialBlock 7427 256 := ⟨[7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547,
  7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673,
  7681],by decide +kernel⟩

def trialBlock30 : BitSieve.TrialBlock 7683 256 := ⟨[7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829,
  7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937],by decide +kernel⟩

def trialBlock31 : BitSieve.TrialBlock 7939 256 := ⟨[7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101,
  8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191],by decide +kernel⟩

def trialBlock32 : BitSieve.TrialBlock 8195 256 := ⟨[8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317,
  8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447],by decide +kernel⟩

def trialBlock33 : BitSieve.TrialBlock 8451 256 := ⟨[8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623,
  8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699],by decide +kernel⟩

def trialBlock34 : BitSieve.TrialBlock 8707 256 := ⟨[8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831,
  8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951],by decide +kernel⟩

def trialBlock35 : BitSieve.TrialBlock 8963 256 := ⟨[8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103,
  9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209],by decide +kernel⟩

def trialBlock36 : BitSieve.TrialBlock 9219 256 := ⟨[9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349,
  9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473],by decide +kernel⟩

def trialBlock37 : BitSieve.TrialBlock 9475 256 := ⟨[9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631,
  9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721],by decide +kernel⟩

def trialBlock38 : BitSieve.TrialBlock 9731 256 := ⟨[9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851,
  9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973],by decide +kernel⟩

def trialBlock39 : BitSieve.TrialBlock 9987 256 := ⟨[10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141,
  10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223],by decide +kernel⟩

def trialBlock40 : BitSieve.TrialBlock 10243 256 := ⟨[10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343,
  10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487],by decide +kernel⟩

def trialBlock41 : BitSieve.TrialBlock 10499 256 := ⟨[10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651,
  10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753],by decide +kernel⟩

def trialBlock42 : BitSieve.TrialBlock 10755 256 := ⟨[10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909,
  10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003],by decide +kernel⟩

def trialBlock43 : BitSieve.TrialBlock 11011 256 := ⟨[11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161,
  11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261],by decide +kernel⟩

def trialBlock44 : BitSieve.TrialBlock 11267 256 := ⟨[11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423,
  11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519],by decide +kernel⟩

def trialBlock45 : BitSieve.TrialBlock 11523 256 := ⟨[11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701,
  11717, 11719, 11731, 11743, 11777],by decide +kernel⟩

def trialBlock46 : BitSieve.TrialBlock 11779 256 := ⟨[11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903,
  11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011],by decide +kernel⟩

def trialBlock47 : BitSieve.TrialBlock 12035 256 := ⟨[12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161,
  12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289],by decide +kernel⟩

def trialBlock48 : BitSieve.TrialBlock 12291 256 := ⟨[12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451,
  12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541],by decide +kernel⟩

def trialBlock49 : BitSieve.TrialBlock 12547 256 := ⟨[12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671,
  12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799],by decide +kernel⟩

def trialBlock50 : BitSieve.TrialBlock 12803 256 := ⟨[12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953,
  12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049],by decide +kernel⟩

def trialBlock51 : BitSieve.TrialBlock 13059 256 := ⟨[13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217,
  13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313],by decide +kernel⟩

def trialBlock52 : BitSieve.TrialBlock 13315 256 := ⟨[13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469,
  13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567],by decide +kernel⟩

def trialBlock53 : BitSieve.TrialBlock 13571 256 := ⟨[13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709,
  13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807],by decide +kernel⟩

def trialBlock54 : BitSieve.TrialBlock 13827 256 := ⟨[13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963,
  13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081],by decide +kernel⟩

def trialBlock55 : BitSieve.TrialBlock 14083 256 := ⟨[14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281,
  14293, 14303, 14321, 14323, 14327],by decide +kernel⟩

def trialBlock56 : BitSieve.TrialBlock 14339 256 := ⟨[14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479,
  14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593],by decide +kernel⟩

def trialBlock57 : BitSieve.TrialBlock 14595 256 := ⟨[14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741,
  14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843],by decide +kernel⟩

def trialBlock58 : BitSieve.TrialBlock 14851 256 := ⟨[14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013,
  15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101],by decide +kernel⟩

def trialBlock59 : BitSieve.TrialBlock 15107 256 := ⟨[15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259,
  15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361],by decide +kernel⟩

def trialBlock60 : BitSieve.TrialBlock 15363 256 := ⟨[15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511,
  15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607],by decide +kernel⟩

def trialBlock61 : BitSieve.TrialBlock 15619 256 := ⟨[15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739,
  15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859],by decide +kernel⟩

def trialBlock62 : BitSieve.TrialBlock 15875 256 := ⟨[15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007,
  16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127],by decide +kernel⟩

def trialBlock63 : BitSieve.TrialBlock 16131 256 := ⟨[16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319,
  16333, 16339, 16349, 16361, 16363, 16369, 16381],by decide +kernel⟩

def trialBlock64 : BitSieve.TrialBlock 16387 256 := ⟨[16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553,
  16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633],by decide +kernel⟩

def trialBlock65 : BitSieve.TrialBlock 16643 256 := ⟨[16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811,
  16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889],by decide +kernel⟩

def trialBlock66 : BitSieve.TrialBlock 16899 256 := ⟨[16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029,
  17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137],by decide +kernel⟩

def trialBlock67 : BitSieve.TrialBlock 17155 256 := ⟨[17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321,
  17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401],by decide +kernel⟩

def trialBlock68 : BitSieve.TrialBlock 17411 256 := ⟨[17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551,
  17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659],by decide +kernel⟩

def trialBlock69 : BitSieve.TrialBlock 17667 256 := ⟨[17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837,
  17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921],by decide +kernel⟩

def trialBlock70 : BitSieve.TrialBlock 17923 256 := ⟨[17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059,
  18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169],by decide +kernel⟩

def trialBlock71 : BitSieve.TrialBlock 18179 256 := ⟨[18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307,
  18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433],by decide +kernel⟩

def trialBlock72 : BitSieve.TrialBlock 18435 256 := ⟨[18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587,
  18593, 18617, 18637, 18661, 18671, 18679],by decide +kernel⟩

def trialBlock73 : BitSieve.TrialBlock 18691 256 := ⟨[18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869,
  18899, 18911, 18913, 18917, 18919],by decide +kernel⟩

def trialBlock74 : BitSieve.TrialBlock 18947 256 := ⟨[18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121,
  19139, 19141, 19157, 19163, 19181, 19183],by decide +kernel⟩

def trialBlock75 : BitSieve.TrialBlock 19203 256 := ⟨[19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373,
  19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457],by decide +kernel⟩

def trialBlock76 : BitSieve.TrialBlock 19459 256 := ⟨[19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583,
  19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709],by decide +kernel⟩

def trialBlock77 : BitSieve.TrialBlock 19715 256 := ⟨[19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861,
  19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963],by decide +kernel⟩

def trialBlock78 : BitSieve.TrialBlock 19971 256 := ⟨[19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107,
  20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219],by decide +kernel⟩

def trialBlock79 : BitSieve.TrialBlock 20227 256 := ⟨[20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369,
  20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479],by decide +kernel⟩

def trialBlock80 : BitSieve.TrialBlock 20483 256 := ⟨[20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663,
  20681, 20693, 20707, 20717, 20719, 20731],by decide +kernel⟩

def trialBlock81 : BitSieve.TrialBlock 20739 256 := ⟨[20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897,
  20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983],by decide +kernel⟩

def trialBlock82 : BitSieve.TrialBlock 20995 256 := ⟨[21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143,
  21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247],by decide +kernel⟩

def trialBlock83 : BitSieve.TrialBlock 21251 256 := ⟨[21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401, 21407,
  21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503],by decide +kernel⟩

def trialBlock84 : BitSieve.TrialBlock 21507 256 := ⟨[21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617,
  21647, 21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757],by decide +kernel⟩

def trialBlock85 : BitSieve.TrialBlock 21763 256 := ⟨[21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911,
  21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003, 22013],by decide +kernel⟩

def trialBlock86 : BitSieve.TrialBlock 22019 256 := ⟨[22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133,
  22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273],by decide +kernel⟩

def trialBlock87 : BitSieve.TrialBlock 22275 256 := ⟨[22277, 22279, 22283, 22291, 22303, 22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441,
  22447, 22453, 22469, 22481, 22483, 22501, 22511],by decide +kernel⟩

def trialBlock88 : BitSieve.TrialBlock 22531 256 := ⟨[22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679,
  22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783],by decide +kernel⟩

def trialBlock89 : BitSieve.TrialBlock 22787 256 := ⟨[22787, 22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963,
  22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041],by decide +kernel⟩

def trialBlock90 : BitSieve.TrialBlock 23043 128 := ⟨[23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167],by decide +kernel⟩

def trialTable : BitSieve.TrialBlock 3 23168 := ((((((trialBlock0.join trialBlock1).join (trialBlock2.join (trialBlock3.join trialBlock4))).join ((trialBlock5.join (trialBlock6.join trialBlock7)).join (trialBlock8.join (trialBlock9.join trialBlock10)))).join (((trialBlock11.join trialBlock12).join (trialBlock13.join (trialBlock14.join trialBlock15))).join ((trialBlock16.join (trialBlock17.join trialBlock18)).join (trialBlock19.join (trialBlock20.join trialBlock21))))).join ((((trialBlock22.join trialBlock23).join (trialBlock24.join (trialBlock25.join trialBlock26))).join ((trialBlock27.join (trialBlock28.join trialBlock29)).join (trialBlock30.join (trialBlock31.join trialBlock32)))).join (((trialBlock33.join (trialBlock34.join trialBlock35)).join (trialBlock36.join (trialBlock37.join trialBlock38))).join ((trialBlock39.join (trialBlock40.join trialBlock41)).join (trialBlock42.join (trialBlock43.join trialBlock44)))))).join (((((trialBlock45.join trialBlock46).join (trialBlock47.join (trialBlock48.join trialBlock49))).join ((trialBlock50.join (trialBlock51.join trialBlock52)).join (trialBlock53.join (trialBlock54.join trialBlock55)))).join (((trialBlock56.join (trialBlock57.join trialBlock58)).join (trialBlock59.join (trialBlock60.join trialBlock61))).join ((trialBlock62.join (trialBlock63.join trialBlock64)).join (trialBlock65.join (trialBlock66.join trialBlock67))))).join ((((trialBlock68.join trialBlock69).join (trialBlock70.join (trialBlock71.join trialBlock72))).join ((trialBlock73.join (trialBlock74.join trialBlock75)).join (trialBlock76.join (trialBlock77.join trialBlock78)))).join (((trialBlock79.join (trialBlock80.join trialBlock81)).join (trialBlock82.join (trialBlock83.join trialBlock84))).join ((trialBlock85.join (trialBlock86.join trialBlock87)).join (trialBlock88.join (trialBlock89.join trialBlock90)))))))

def trialDivisors : List ℕ := trialTable.values

private theorem trials_eq : trialDivisors = BitSieve.divisors layout.cutoff :=
  BitSieve.TrialBlock.complete (m := layout.cutoff) trialTable
private abbrev AlignedRange := PartStream.CheckedRange layout.Aligned
private theorem aligned0 : AlignedRange 0 4 := by decide +kernel
private theorem aligned4 : AlignedRange 4 4 := by decide +kernel
private theorem aligned8 : AlignedRange 8 4 := by decide +kernel
private theorem aligned12 : AlignedRange 12 4 := by decide +kernel
private theorem aligned16 : AlignedRange 16 4 := by decide +kernel
private theorem aligned20 : AlignedRange 20 4 := by decide +kernel
private theorem aligned24 : AlignedRange 24 4 := by decide +kernel
private theorem aligned28 : AlignedRange 28 4 := by decide +kernel
private theorem aligned32 : AlignedRange 32 4 := by decide +kernel
private theorem aligned36 : AlignedRange 36 4 := by decide +kernel
private theorem aligned40 : AlignedRange 40 4 := by decide +kernel
private theorem aligned44 : AlignedRange 44 4 := by decide +kernel
private theorem aligned48 : AlignedRange 48 4 := by decide +kernel
private theorem aligned52 : AlignedRange 52 4 := by decide +kernel
private theorem aligned56 : AlignedRange 56 4 := by decide +kernel
private theorem aligned60 : AlignedRange 60 4 := by decide +kernel
private theorem aligned64 : AlignedRange 64 4 := by decide +kernel
private theorem aligned68 : AlignedRange 68 4 := by decide +kernel
private theorem aligned72 : AlignedRange 72 4 := by decide +kernel
private theorem aligned76 : AlignedRange 76 4 := by decide +kernel
private theorem aligned80 : AlignedRange 80 4 := by decide +kernel
private theorem aligned84 : AlignedRange 84 4 := by decide +kernel
private theorem aligned88 : AlignedRange 88 4 := by decide +kernel
private theorem aligned92 : AlignedRange 92 4 := by decide +kernel
private theorem aligned96 : AlignedRange 96 4 := by decide +kernel
private theorem aligned100 : AlignedRange 100 4 := by decide +kernel
private theorem aligned104 : AlignedRange 104 4 := by decide +kernel
private theorem aligned108 : AlignedRange 108 4 := by decide +kernel
private theorem aligned112 : AlignedRange 112 4 := by decide +kernel
private theorem aligned116 : AlignedRange 116 4 := by decide +kernel
private theorem aligned120 : AlignedRange 120 4 := by decide +kernel
private theorem aligned124 : AlignedRange 124 4 := by decide +kernel
private theorem aligned128 : AlignedRange 128 4 := by decide +kernel
private theorem aligned132 : AlignedRange 132 4 := by decide +kernel
private theorem aligned136 : AlignedRange 136 4 := by decide +kernel
private theorem aligned140 : AlignedRange 140 4 := by decide +kernel
private theorem aligned144 : AlignedRange 144 4 := by decide +kernel
private theorem aligned148 : AlignedRange 148 4 := by decide +kernel
private theorem aligned152 : AlignedRange 152 4 := by decide +kernel
private theorem aligned156 : AlignedRange 156 4 := by decide +kernel
private theorem aligned160 : AlignedRange 160 4 := by decide +kernel
private theorem aligned164 : AlignedRange 164 4 := by decide +kernel
private theorem aligned168 : AlignedRange 168 4 := by decide +kernel
private theorem aligned172 : AlignedRange 172 3 := by decide +kernel

private theorem allAligned : AlignedRange 0 175 := (((((aligned0.append aligned4).append (aligned8.append (aligned12.append aligned16))).append ((aligned20.append (aligned24.append aligned28)).append (aligned32.append (aligned36.append aligned40)))).append (((aligned44.append aligned48).append (aligned52.append (aligned56.append aligned60))).append ((aligned64.append (aligned68.append aligned72)).append (aligned76.append (aligned80.append aligned84))))).append ((((aligned88.append aligned92).append (aligned96.append (aligned100.append aligned104))).append ((aligned108.append (aligned112.append aligned116)).append (aligned120.append (aligned124.append aligned128)))).append (((aligned132.append aligned136).append (aligned140.append (aligned144.append aligned148))).append ((aligned152.append (aligned156.append aligned160)).append (aligned164.append (aligned168.append aligned172))))))
private theorem alignment : ∀ j < layout.numBins, layout.Aligned j :=
  fun j hj => by simpa only [Nat.zero_add] using allAligned ⟨j,hj⟩

private theorem batch0 : layout.CheckedRange 0 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch1 : layout.CheckedRange 1 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch2 : layout.CheckedRange 2 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch3 : layout.CheckedRange 3 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch4 : layout.CheckedRange 4 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch5 : layout.CheckedRange 5 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch6 : layout.CheckedRange 6 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch7 : layout.CheckedRange 7 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch8 : layout.CheckedRange 8 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch9 : layout.CheckedRange 9 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch10 : layout.CheckedRange 10 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch11 : layout.CheckedRange 11 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch12 : layout.CheckedRange 12 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch13 : layout.CheckedRange 13 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch14 : layout.CheckedRange 14 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch15 : layout.CheckedRange 15 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch16 : layout.CheckedRange 16 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch17 : layout.CheckedRange 17 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch18 : layout.CheckedRange 18 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch19 : layout.CheckedRange 19 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch20 : layout.CheckedRange 20 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch21 : layout.CheckedRange 21 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch22 : layout.CheckedRange 22 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch23 : layout.CheckedRange 23 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch24 : layout.CheckedRange 24 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch25 : layout.CheckedRange 25 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch26 : layout.CheckedRange 26 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch27 : layout.CheckedRange 27 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch28 : layout.CheckedRange 28 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch29 : layout.CheckedRange 29 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch30 : layout.CheckedRange 30 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch31 : layout.CheckedRange 31 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch32 : layout.CheckedRange 32 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch33 : layout.CheckedRange 33 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch34 : layout.CheckedRange 34 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch35 : layout.CheckedRange 35 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch36 : layout.CheckedRange 36 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch37 : layout.CheckedRange 37 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch38 : layout.CheckedRange 38 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch39 : layout.CheckedRange 39 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch40 : layout.CheckedRange 40 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch41 : layout.CheckedRange 41 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch42 : layout.CheckedRange 42 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch43 : layout.CheckedRange 43 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch44 : layout.CheckedRange 44 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch45 : layout.CheckedRange 45 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch46 : layout.CheckedRange 46 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch47 : layout.CheckedRange 47 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch48 : layout.CheckedRange 48 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch49 : layout.CheckedRange 49 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch50 : layout.CheckedRange 50 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch51 : layout.CheckedRange 51 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch52 : layout.CheckedRange 52 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch53 : layout.CheckedRange 53 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch54 : layout.CheckedRange 54 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch55 : layout.CheckedRange 55 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch56 : layout.CheckedRange 56 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch57 : layout.CheckedRange 57 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch58 : layout.CheckedRange 58 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch59 : layout.CheckedRange 59 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch60 : layout.CheckedRange 60 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch61 : layout.CheckedRange 61 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch62 : layout.CheckedRange 62 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch63 : layout.CheckedRange 63 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch64 : layout.CheckedRange 64 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch65 : layout.CheckedRange 65 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch66 : layout.CheckedRange 66 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch67 : layout.CheckedRange 67 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch68 : layout.CheckedRange 68 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch69 : layout.CheckedRange 69 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch70 : layout.CheckedRange 70 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch71 : layout.CheckedRange 71 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch72 : layout.CheckedRange 72 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch73 : layout.CheckedRange 73 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch74 : layout.CheckedRange 74 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch75 : layout.CheckedRange 75 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch76 : layout.CheckedRange 76 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch77 : layout.CheckedRange 77 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch78 : layout.CheckedRange 78 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch79 : layout.CheckedRange 79 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch80 : layout.CheckedRange 80 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch81 : layout.CheckedRange 81 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch82 : layout.CheckedRange 82 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch83 : layout.CheckedRange 83 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch84 : layout.CheckedRange 84 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch85 : layout.CheckedRange 85 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch86 : layout.CheckedRange 86 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch87 : layout.CheckedRange 87 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch88 : layout.CheckedRange 88 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch89 : layout.CheckedRange 89 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch90 : layout.CheckedRange 90 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch91 : layout.CheckedRange 91 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch92 : layout.CheckedRange 92 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch93 : layout.CheckedRange 93 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch94 : layout.CheckedRange 94 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch95 : layout.CheckedRange 95 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch96 : layout.CheckedRange 96 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch97 : layout.CheckedRange 97 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch98 : layout.CheckedRange 98 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch99 : layout.CheckedRange 99 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch100 : layout.CheckedRange 100 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch101 : layout.CheckedRange 101 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch102 : layout.CheckedRange 102 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch103 : layout.CheckedRange 103 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch104 : layout.CheckedRange 104 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch105 : layout.CheckedRange 105 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch106 : layout.CheckedRange 106 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch107 : layout.CheckedRange 107 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch108 : layout.CheckedRange 108 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch109 : layout.CheckedRange 109 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch110 : layout.CheckedRange 110 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch111 : layout.CheckedRange 111 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch112 : layout.CheckedRange 112 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch113 : layout.CheckedRange 113 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch114 : layout.CheckedRange 114 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch115 : layout.CheckedRange 115 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch116 : layout.CheckedRange 116 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch117 : layout.CheckedRange 117 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch118 : layout.CheckedRange 118 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch119 : layout.CheckedRange 119 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch120 : layout.CheckedRange 120 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch121 : layout.CheckedRange 121 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch122 : layout.CheckedRange 122 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch123 : layout.CheckedRange 123 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch124 : layout.CheckedRange 124 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch125 : layout.CheckedRange 125 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch126 : layout.CheckedRange 126 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch127 : layout.CheckedRange 127 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch128 : layout.CheckedRange 128 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch129 : layout.CheckedRange 129 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch130 : layout.CheckedRange 130 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch131 : layout.CheckedRange 131 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch132 : layout.CheckedRange 132 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch133 : layout.CheckedRange 133 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch134 : layout.CheckedRange 134 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch135 : layout.CheckedRange 135 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch136 : layout.CheckedRange 136 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch137 : layout.CheckedRange 137 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch138 : layout.CheckedRange 138 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch139 : layout.CheckedRange 139 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch140 : layout.CheckedRange 140 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch141 : layout.CheckedRange 141 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch142 : layout.CheckedRange 142 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch143 : layout.CheckedRange 143 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch144 : layout.CheckedRange 144 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch145 : layout.CheckedRange 145 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch146 : layout.CheckedRange 146 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch147 : layout.CheckedRange 147 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch148 : layout.CheckedRange 148 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch149 : layout.CheckedRange 149 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch150 : layout.CheckedRange 150 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch151 : layout.CheckedRange 151 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch152 : layout.CheckedRange 152 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch153 : layout.CheckedRange 153 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch154 : layout.CheckedRange 154 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch155 : layout.CheckedRange 155 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch156 : layout.CheckedRange 156 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch157 : layout.CheckedRange 157 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch158 : layout.CheckedRange 158 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch159 : layout.CheckedRange 159 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch160 : layout.CheckedRange 160 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch161 : layout.CheckedRange 161 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch162 : layout.CheckedRange 162 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch163 : layout.CheckedRange 163 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch164 : layout.CheckedRange 164 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch165 : layout.CheckedRange 165 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch166 : layout.CheckedRange 166 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch167 : layout.CheckedRange 167 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch168 : layout.CheckedRange 168 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch169 : layout.CheckedRange 169 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch170 : layout.CheckedRange 170 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch171 : layout.CheckedRange 171 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch172 : layout.CheckedRange 172 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch173 : layout.CheckedRange 173 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)
private theorem batch174 : layout.CheckedRange 174 1 :=
  BitSieve.checkedRange_of_masks trialDivisors trials_eq alignment (by decide) (by decide +kernel)

theorem valid : layout.Valid where
  alignment := alignment
  indices := by decide +kernel
  initial := by decide +kernel
  final := by decide +kernel
  masks := (((((((batch0.append batch1).append (batch2.append (batch3.append batch4))).append ((batch5.append batch6).append (batch7.append (batch8.append batch9)))).append (((batch10.append batch11).append (batch12.append (batch13.append batch14))).append ((batch15.append (batch16.append batch17)).append (batch18.append (batch19.append batch20))))).append ((((batch21.append batch22).append (batch23.append (batch24.append batch25))).append ((batch26.append (batch27.append batch28)).append (batch29.append (batch30.append batch31)))).append (((batch32.append batch33).append (batch34.append (batch35.append batch36))).append ((batch37.append (batch38.append batch39)).append (batch40.append (batch41.append batch42)))))).append (((((batch43.append batch44).append (batch45.append (batch46.append batch47))).append ((batch48.append (batch49.append batch50)).append (batch51.append (batch52.append batch53)))).append (((batch54.append batch55).append (batch56.append (batch57.append batch58))).append ((batch59.append (batch60.append batch61)).append (batch62.append (batch63.append batch64))))).append ((((batch65.append batch66).append (batch67.append (batch68.append batch69))).append ((batch70.append (batch71.append batch72)).append (batch73.append (batch74.append batch75)))).append (((batch76.append batch77).append (batch78.append (batch79.append batch80))).append ((batch81.append (batch82.append batch83)).append (batch84.append (batch85.append batch86))))))).append ((((((batch87.append batch88).append (batch89.append (batch90.append batch91))).append ((batch92.append (batch93.append batch94)).append (batch95.append (batch96.append batch97)))).append (((batch98.append batch99).append (batch100.append (batch101.append batch102))).append ((batch103.append (batch104.append batch105)).append (batch106.append (batch107.append batch108))))).append ((((batch109.append batch110).append (batch111.append (batch112.append batch113))).append ((batch114.append (batch115.append batch116)).append (batch117.append (batch118.append batch119)))).append (((batch120.append batch121).append (batch122.append (batch123.append batch124))).append ((batch125.append (batch126.append batch127)).append (batch128.append (batch129.append batch130)))))).append (((((batch131.append batch132).append (batch133.append (batch134.append batch135))).append ((batch136.append (batch137.append batch138)).append (batch139.append (batch140.append batch141)))).append (((batch142.append batch143).append (batch144.append (batch145.append batch146))).append ((batch147.append (batch148.append batch149)).append (batch150.append (batch151.append batch152))))).append ((((batch153.append batch154).append (batch155.append (batch156.append batch157))).append ((batch158.append (batch159.append batch160)).append (batch161.append (batch162.append batch163)))).append (((batch164.append batch165).append (batch166.append (batch167.append batch168))).append ((batch169.append (batch170.append batch171)).append (batch172.append (batch173.append batch174))))))))

theorem labels_weight (j p : ℕ) (hj : j < 175) (hp : p ∈ labels j) :
    binWeight p = weightAt (3298+j) := PrimeLayout.labels_weight valid j p hj (labels_eq ▸ hp)

theorem primeList_eq : primeList 21 = bins.flatMap labels := by
  have h := PrimeLayout.primeList_eq valid
  rw [show layout.part = 21 from rfl, ← show bins = layout.bins from rfl,
    ← show labels = layout.labels from labels_eq] at h
  exact h

end Sarkozy.PaperNumbers.HistogramReplay.PrimePart21
