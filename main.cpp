#include <iostream>
#include <vector>
#include <string>
#include <cctype>
#include <cstdlib> // 用于解决控制台输出编码不兼容的问题
#include <fstream>
using namespace std;

const int INF = 1e7;    // 用于定义无穷大，方便
const int N = 14;       // 赛场节点数量

// 地图节点
struct Spot {
    string name;  // 节点名字
    string intro; // 节点作用说明
};

// 邻接表边结构
struct Edge {
    int to;       // 边的终点（相连的相邻节点编号）
    int weight;   // 边的权重（此处我将权重定为实际物理位置）
};

// 堆中节点
struct HeapNode {
    int u;    // 当前节点的编号
    int dist; // 起点到当前节点 u 的累积最短距离
};

// 小顶堆 
struct MinHeap {
    // 使用数组模拟完全二叉树，索引从 1 开始
    HeapNode h[1000]; 
    int size = 0; // 当前堆内元素数量

    // 新节点入堆
    void push(int u, int d) {
        int i = ++size; // 新节点插入完全二叉树

        // 如果当前节点不是根节点，且其父节点的距离数值大于当前节点的距离数值
        while (i > 1 && h[i/2].dist > d) { 
            h[i] = h[i/2];   // 父节点下沉
            i /= 2;          // 当前节点位置位置上移
        }
        h[i] = {u, d};       // 找到合适位置，存入新节点
    }

    // 出堆操作
    HeapNode pop() {
        HeapNode res = h[1];         // 取出堆顶
        HeapNode last = h[size--];   // 取出堆的最后一个元素放在堆顶
        int i = 1, child;            // 从堆顶开始向下比较
        
        // 取出堆顶后的下沉调整过程
        while (i * 2 <= size) {
            child = i * 2; // 左孩子
            // 如果右孩子存在，且右孩子的距离数值小于左孩子，则将比较对象设为孩子
            if (child != size && h[child + 1].dist < h[child].dist) child++;
            
            // 如果新堆顶的距离大于左孩子的距离，则左孩子节点上浮
            if (last.dist > h[child].dist) { 
                h[i] = h[child]; 
                i = child; 
            }
            else break; // 如果新的堆顶元素经过比较已经小于等于所有子节点，跳出循环
        }
        h[i] = last; // 将新的堆顶元素放到最终确定的平衡位置
        return res;  // 返回之前我们取出的节点
    }

    // 判断堆是否为空，防止除零错误
    bool empty() {
    if (size == 0) {
        return true;  // 如果大小为0，说明空了，返回真
    } else {
        return false; // 如果大小不为0，说明没空，返回假
    }
}
};

// 封装一个地图对象，如有需要后续可以模块化导入其他地方
class TacticalMap {
    Spot spots[N + 1];         // 存储节点
    vector<Edge> adj[N + 1];   // 邻接表数组，adj[i] 存储节点 i 的所有相连边

    // 添加无向图的边
    void addEdge(int u, int v, int w) {
        adj[u].push_back({v, w}); // u 到 v，权重为 w
        adj[v].push_back({u, w}); // v 到 u，权重为 w 
    }

    // 用于模糊搜索，解决大小写混合的问题
    bool matchIgnoreCase(string s, string key) {
        // 将原字符串和搜索关键词全部转换为小写
        for (char& c : s) c = tolower(c);
        for (char& c : key) c = tolower(c);
        // 判断 key 是否是 s 的子串
        bool result; // 先准备一个变量存结果
        int pos = s.find(key); // 第一步：去找，并把结果位置存入变量 pos

        if (pos != string::npos) { 
            // 第二步：判断 pos 是不是等于“没找到”的特殊值
            result = true;  // 如果不是，说明找到了
        } else {
            result = false; // 否则就是没找到
        }
        return result;
    }

    // 寻路算法
    int dijkstra(int s, int t, int pre[], int ban_u = -1, int ban_v = -1) {
        /*  参数说明：
            s(起点), t(终点), 
            pre[](路径前驱数组), 
            ban_u/ban_v(被屏蔽的边，用于计算次优路径) */

        int dis[N + 1];          // 记录起点到各点的最短距离
        int vis[N + 1] = {0};    // 访问标记数组，防止节点被重复扩展

        // 初始化所有距离为无穷大，前驱为空 (-1)
        for (int i = 1; i <= N; ++i) { 
            dis[i] = INF; 
            pre[i] = -1; 
        }
        
        dis[s] = 0;     // 起点到自身的距离为 0
        MinHeap hp;     // 实例化一个小顶堆
        hp.push(s, 0);  // 将起点入堆

        // 当堆不为空时持续搜索路径
        while (!hp.empty()) {
            int u = hp.pop().u;   // 取出堆顶
            if (vis[u]) continue; // 如果该节点已被完全处理过，则跳过 
            vis[u] = 1;           // 标记为已处理
 
            // 遍历节点u的所有相邻边
            for (auto& edge : adj[u]) {
                int v = edge.to, w = edge.weight;
                
                // 【核心删边逻辑】如果在计算备选路径时，当前边正好是被指定屏蔽的受损边，则跳过它
                if ((u == ban_u && v == ban_v) || (u == ban_v && v == ban_u)) continue; 
                
                // 松弛操作 ：如果通过 u 到达 v 的距离比当前记录的更短
                if (dis[v] > dis[u] + w) {
                    dis[v] = dis[u] + w; // 更新最短距离
                    pre[v] = u;          // 记录节点 v 是由节点 u 走过来的
                    hp.push(v, dis[v]);  // 将更新后的节点 v 压入堆中继续比较
                }
            }
        }
        return dis[t]; // 返回最终最短距离
    }

    // 根据前驱数组得出完整的行动路径
    void printPath(int pre[], int t, int dis_t) {
        vector<int> path;
        // 从终点t开始，通过pre数组反向查找，直到起点为(-1)
        for (int v = t; v != -1; v = pre[v]) path.push_back(v);
        
        cout << "Path Nodes Count: " << path.size() << "\nPath: ";
        // 由于path里存的是逆序，从后往前倒序输出
        for (int i = path.size() - 1; i >= 0; i--) {
            cout << spots[path[i]].name << (i ? " -> " : "\n");
        }
        cout << "Distance: " << dis_t << " m\n";
    }

public:
    // 构造函数：初始化赛场的地点信息和连通网络
    TacticalMap() {
        // 初始化赛场地点 (共14个节点)
        spots[1] = {"Red_Base", "红方基地:红方受保护的复活与核心区"};
        spots[2] = {"Red_Supply", "红方补给:红方回血与弹药补充"};
        spots[3] = {"Red_Outpost", "红方前哨站:提供早期视野"};
        spots[4] = {"Red_Energy", "红方能量机关:激活增益BUFF"};
        spots[5] = {"Red_Ramp", "红方斜坡:红方非跳跃机器人的上坡通道"};
        spots[6] = {"Red_Resource", "红方资源岛:平地资源争夺区"};
        spots[7] = {"Central_Highway_A", "中心公路:贯穿全场的平坦快速通道"};
        spots[8] = {"Central_Highway_B", "中心公路:贯穿全场的平坦快速通道"};
        spots[9] = {"Blue_Ramp", "蓝方斜坡:蓝方非跳跃机器人的上坡通道"};
        spots[10] = {"Blue_Resource", "蓝方资源岛:蓝方平地资源争夺区"};
        spots[11] = {"Blue_Energy", "蓝方能量机关:激活增益BUFF"};
        spots[12] = {"Blue_Outpost", "蓝方前哨站:蓝方视野锚点"};
        spots[13] = {"Blue_Supply", "蓝方补给:蓝方回血与弹药补充"};
        spots[14] = {"Blue_Base", "蓝方基地:蓝方受保护的复活与核心区"};

        // 从外部文件动态读取边和权重
        ifstream fin("C:\\Users\\Avenir\\Desktop\\Course_design\\map_data.txt");

        // 当找不到map_txt.cpp时的提示手段
        if (!fin.is_open()) {
            cout << "\n(错误!!!)未找到 map_data.txt 文件，图数据为空！请检查文件是否存在。\n\n";
        }

        int u, v, w;
        while (fin >> u >> v >> w) {
            addEdge(u, v, w);
        }
        fin.close();
    }

    void queryLocation() {
        /* 菜单功能1：查询所有赛场节点位置并查看详细信息 */

        // 先打印所有编号和地名
        for (int i = 1; i <= N; ++i) cout << "<" << i << "> " << spots[i].name << "\n";
        int x; 
        cout << "Enter number: "; 
        cin >> x;
        // 如果输入的查询数字超出我们的节点范围，只输出有效节点的信息
        if (x >= 1 && x <= N) cout << spots[x].name << "\n" << spots[x].intro << "\n";
    }

    void shortestPath() {
        /* 菜单功能2：计算两节点间的最短战术路径 */

        int s, t, pre[N + 1];
        cout << "Start: "; cin >> s; 
        cout << "End: "; cin >> t;
        
        // 判断输入编号是否合法，且起点不能等于终点
        if (s < 1 || s > N || t < 1 || t > N || s == t) return;
        
        int dist = dijkstra(s, t, pre);
        if (dist >= INF) cout <<"[No Path]\n";   // 当无路可走的时候
        else printPath(pre, t, dist);
    }

    void searchKeyword() {
        /* 菜单功能3：根据关键字查询节点 */
        string key; 
        cout << "Enter keyword: "; 
        cin >> key;
        bool found = false;
        
        // 遍历所有节点，查询成功时
        for (int i = 1; i <= N; ++i) {
            if (matchIgnoreCase(spots[i].name, key)) {
                cout << "<" << i << "> " << spots[i].name << "\n";
                found = true;
            }
        }
        // 查询不到时
        if (!found) cout << "No matching location.\n";
    }

    void alternativePath() {
        /* 菜单功能4：生成最短路径以及一条长度相等或略长的备选战术路径 */

        int s, t, pre1[N + 1], pre2[N + 1];
        cout << "Start: "; cin >> s; cout << "End: "; cin >> t;
        if (s < 1 || s > N || t < 1 || t > N) return;
        
        // 先算出绝对最短的原始路径
        int best = dijkstra(s, t, pre1);
        if (best >= INF) { 
            cout << "No path.\n"; 
            return;
        }
        cout << "\n[Shortest Tactical Path]\n";
        printPath(pre1, t, best);

        int second = INF;
        vector<int> path;
        // 提取绝对最短路径上的所有节点，放入 vector 中
        for (int v = t; v != -1; v = pre1[v]) path.push_back(v);

        // 遍历最短路径上的每一段边，并假设每个边都被封锁一次
        for (size_t i = 1; i < path.size(); ++i) {
            int u = path[i], v = path[i - 1]; // 提取路径中相邻的两点构成一条边
            int pre_tmp[N + 1];
            
            // 重新调用 dijkstra，传入临时屏蔽这条边
            int d = dijkstra(s, t, pre_tmp, u, v);
            
            // 如果新算出的路线连通，且距离大于等于最短路，且比记录过的备选路径要短
            if (d >= best && d < second) {
                second = d;  // 更新次优路径长度
                for (int k = 1; k <= N; ++k) pre2[k] = pre_tmp[k];  // 将这条次优路径的前驱关系完整保存下来
            }
        }

        // 输出次优备选路径结果
        if (second < INF) {
            cout << "\n[Equal/Second Best Alternative]\n";
            printPath(pre2, t, second);
        } else {
            // 当所有边都被删一遍也没找到别的路，说明该图两点间仅有一条单向通道
            cout << "\nNo alternative route available.\n";
        }
    }
};

int main() {
    system("chcp 65001");

    TacticalMap tm; // 实例化一个导航系统
    int op;
    
    // 维持控制台持续输入输出
    while (true) {
        cout << "=================================================\n";
        cout << "1. Query Field Location \n";          // 查询赛场地点
        cout << "2. Shortest Tactical Path\n";         // 最短战术路线
        cout << "3. Search Location by Keyword\n";     // 关键词搜索地点
        cout << "4. Shortest + Alternative Route\n";   // 最短路径与备选转移路线
        cout << "0. Exit\nSelect: ";                   // 安全退出
        cin >> op;

        // 输入路由到对应功能方法
        switch (op) {
            case 1: tm.queryLocation(); break;
            case 2: tm.shortestPath(); break;
            case 3: tm.searchKeyword(); break;
            case 4: tm.alternativePath(); break;
            case 0: return 0;   // 输入 0 时程序跳出循环，结束进程
            default: break;     // 如输入无效，重新打印菜单
        } 
    }
    return 0;
}