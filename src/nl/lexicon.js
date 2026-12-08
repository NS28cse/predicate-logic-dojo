// 語彙（パーツ）。ここにあるのは「単語」とその活用形・論理記号・選択制限だけで、
// 問題文そのものは 1 つも含まない。問題は grammar.js の構文規則がこれらを
// 毎回組み合わせて作る。
//
// sort（意味の種類）: person / animal / thing。選択制限に使い、不自然な組み合わせを避ける。
//
//  nouns: 普通名詞。論理では 1 項述語（Student(x): x は学生である）
//  names: 固有名詞。論理では定数（taro）
//  props: 性質（形容詞・状態動詞）。1 項述語
//         aff/neg: 文末の肯定・否定形, attrAff/attrNeg: 名詞を修飾する形
//  rels:  2 項関係（他動詞）。R(x,y): x が y を〜する
//         act/actNeg: 能動の肯定・否定, pass/passNeg: 受動（null なら受動不可）
//         obj: 目的語の助詞, subj/objSorts: 選択制限

export const THEMES = [
  {
    id: 'school',
    name: '学校',
    nouns: [
      { sym: 'Student', ja: '学生', sort: 'person' },
      { sym: 'Teacher', ja: '先生', sort: 'person' },
    ],
    names: [
      { sym: 'taro', ja: '太郎', sort: 'person' },
      { sym: 'hanako', ja: '花子', sort: 'person' },
    ],
    props: [
      { sym: 'Diligent', aff: '勤勉である', neg: '勤勉ではない', attrAff: '勤勉な', attrNeg: '勤勉ではない', sorts: ['person'] },
      { sym: 'Sleepy', aff: '眠い', neg: '眠くない', attrAff: '眠い', attrNeg: '眠くない', sorts: ['person'] },
      { sym: 'Tired', aff: '疲れている', neg: '疲れていない', attrAff: '疲れている', attrNeg: '疲れていない', sorts: ['person'] },
    ],
    rels: [
      { sym: 'Respects', act: '尊敬している', actNeg: '尊敬していない', pass: '尊敬されている', passNeg: '尊敬されていない', obj: 'を', subj: ['person'], objSorts: ['person'] },
      { sym: 'Knows', act: '知っている', actNeg: '知らない', pass: '知られている', passNeg: '知られていない', obj: 'を', subj: ['person'], objSorts: ['person'] },
      { sym: 'Praises', act: '褒めた', actNeg: '褒めなかった', pass: '褒められた', passNeg: '褒められなかった', obj: 'を', subj: ['person'], objSorts: ['person'] },
    ],
  },
  {
    id: 'animals',
    name: '動物',
    nouns: [
      { sym: 'Cat', ja: '猫', sort: 'animal' },
      { sym: 'Dog', ja: '犬', sort: 'animal' },
      { sym: 'Mouse', ja: 'ネズミ', sort: 'animal' },
    ],
    names: [
      { sym: 'tama', ja: 'タマ', sort: 'animal' },
      { sym: 'pochi', ja: 'ポチ', sort: 'animal' },
    ],
    props: [
      { sym: 'Black', aff: '黒い', neg: '黒くない', attrAff: '黒い', attrNeg: '黒くない', sorts: ['animal'] },
      { sym: 'Sleeping', aff: '眠っている', neg: '眠っていない', attrAff: '眠っている', attrNeg: '眠っていない', sorts: ['animal'] },
      { sym: 'Small', aff: '小さい', neg: '小さくない', attrAff: '小さい', attrNeg: '小さくない', sorts: ['animal'] },
    ],
    rels: [
      { sym: 'Chases', act: '追いかけている', actNeg: '追いかけていない', pass: '追いかけられている', passNeg: '追いかけられていない', obj: 'を', subj: ['animal'], objSorts: ['animal'] },
      { sym: 'Fears', act: '怖がっている', actNeg: '怖がっていない', pass: '怖がられている', passNeg: '怖がられていない', obj: 'を', subj: ['animal'], objSorts: ['animal'] },
      { sym: 'Licks', act: 'なめた', actNeg: 'なめなかった', pass: 'なめられた', passNeg: 'なめられなかった', obj: 'を', subj: ['animal'], objSorts: ['animal'] },
    ],
  },
  {
    id: 'library',
    name: '図書館',
    nouns: [
      { sym: 'Student', ja: '学生', sort: 'person' },
      { sym: 'Librarian', ja: '司書', sort: 'person' },
      { sym: 'Book', ja: '本', sort: 'thing' },
      { sym: 'Novel', ja: '小説', sort: 'thing' },
    ],
    names: [
      { sym: 'taro', ja: '太郎', sort: 'person' },
      { sym: 'hanako', ja: '花子', sort: 'person' },
    ],
    props: [
      { sym: 'Interesting', aff: '面白い', neg: '面白くない', attrAff: '面白い', attrNeg: '面白くない', sorts: ['thing'] },
      { sym: 'Thick', aff: '分厚い', neg: '分厚くない', attrAff: '分厚い', attrNeg: '分厚くない', sorts: ['thing'] },
      { sym: 'Diligent', aff: '勤勉である', neg: '勤勉ではない', attrAff: '勤勉な', attrNeg: '勤勉ではない', sorts: ['person'] },
    ],
    rels: [
      { sym: 'Read', act: '読んだ', actNeg: '読まなかった', pass: '読まれた', passNeg: '読まれなかった', obj: 'を', subj: ['person'], objSorts: ['thing'] },
      { sym: 'Recommends', act: '薦めている', actNeg: '薦めていない', pass: '薦められている', passNeg: '薦められていない', obj: 'を', subj: ['person'], objSorts: ['thing'] },
      { sym: 'Wrote', act: '書いた', actNeg: '書かなかった', pass: '書かれた', passNeg: '書かれなかった', obj: 'を', subj: ['person'], objSorts: ['thing'] },
    ],
  },
  {
    id: 'kitchen',
    name: '食堂',
    nouns: [
      { sym: 'Cook', ja: '料理人', sort: 'person' },
      { sym: 'Guest', ja: '客', sort: 'person' },
      { sym: 'Dish', ja: '料理', sort: 'thing' },
      { sym: 'Dessert', ja: 'デザート', sort: 'thing' },
    ],
    names: [
      { sym: 'ken', ja: '健', sort: 'person' },
      { sym: 'yumi', ja: '由美', sort: 'person' },
    ],
    props: [
      { sym: 'Spicy', aff: '辛い', neg: '辛くない', attrAff: '辛い', attrNeg: '辛くない', sorts: ['thing'] },
      { sym: 'Sweet', aff: '甘い', neg: '甘くない', attrAff: '甘い', attrNeg: '甘くない', sorts: ['thing'] },
      { sym: 'Hungry', aff: '空腹である', neg: '空腹ではない', attrAff: '空腹な', attrNeg: '空腹ではない', sorts: ['person'] },
    ],
    rels: [
      { sym: 'Made', act: '作った', actNeg: '作らなかった', pass: '作られた', passNeg: '作られなかった', obj: 'を', subj: ['person'], objSorts: ['thing'] },
      { sym: 'Ate', act: '食べた', actNeg: '食べなかった', pass: '食べられた', passNeg: '食べられなかった', obj: 'を', subj: ['person'], objSorts: ['thing'] },
      { sym: 'Likes', act: '気に入った', actNeg: '気に入らなかった', pass: '気に入られた', passNeg: '気に入られなかった', obj: 'を', subj: ['person'], objSorts: ['thing', 'person'] },
    ],
  },
];

export const EXIST = { person: ['いる', 'いない'], animal: ['いる', 'いない'], thing: ['ある', 'ない'] };

/** 凡例の説明文 */
export function glossOf(item, kind) {
  switch (kind) {
    case 'noun': return `x は${item.ja}である`;
    case 'prop': return `x は${item.aff}`;
    case 'rel': return `x は y ${item.obj}${item.act}`;
    case 'name': return item.ja;
    default: return '';
  }
}

export function themeById(id) { return THEMES.find((t) => t.id === id); }
